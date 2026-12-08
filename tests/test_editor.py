""" the clip editor's playback, driven in the real window: GStreamer alone, ffmpeg's frames alone, ffmpeg's
frames with GStreamer's sound, and GStreamer on trial beside them. Only what can be seen is checked (the
playhead, the play button, the picture, the ffmpeg processes left), so the code behind it can change.
Run under a display (xvfb-run). """
import os
import shutil
import subprocess
import sys
import time

import vctest

vc = vctest.load()
GLib = vc.GLib
logged = []
vc.log = lambda *a: logged.append(" ".join(str(x) for x in a))

caps_ready = []  # the window has heard what ffmpeg can do (and rebuilt the panel for it)
_caps_ready = vc.MainWindow.caps_ready
vc.MainWindow.caps_ready = lambda self: (_caps_ready(self), caps_ready.append(True))
LONG, SHORT = vctest.media("long.mp4"), vctest.media("a.mp4")  # 20 s and 5 s, 30 fps, with sound
VFR = vctest.media("vfr.mp4")  # 3 s, about 30 fps, its frames unevenly spaced, one missing
SHAKY = vctest.media("shaky.mp4")  # 6 s, 640 x 480, the camera shaking hard
app = vc.App([LONG, SHORT, VFR, SHAKY], [])
PLAYING, PAUSED = "media-playback-pause-symbolic", "media-playback-start-symbolic"
failures = []


# ----- driving the main loop: a step is a generator; `yield` lets GTK run for one tick (20 ms)

def state():
    """ for a failure message: what the panel shows, and (only to help debugging) how it plays """
    p = app.window.panel
    if p is None:
        return "no panel"
    m = p.player.media
    return "{}: position {:.3f}, button {}, view {}{}, player {}, media {}".format(
        p.clip.name, p.position, "pause" if playing(p) else "play", type(p.view.paintable).__name__ if p.view.paintable
        else "still" if p.view.texture else "empty", " (blank)" if p.view.blank else "", p.player.state,
        "none" if m is None else "prepared {} playing {} error {}".format(m.is_prepared(), m.get_playing(),
                                                                          m.get_error())) + \
        (", banner: " + p.banner.get_text()[:90] if p.banner.get_visible() else "")


def wait(cond, secs, what):
    end = time.monotonic() + secs
    while not cond():
        if time.monotonic() > end:
            raise AssertionError("timed out after {} s waiting for {} ({})".format(secs, what, state()))
        yield


def sleep(secs):
    end = time.monotonic() + secs
    while time.monotonic() < end:
        yield


def ffmpeg_on(path, flag=""):
    """ the ffmpeg processes reading `path` (with `flag` in their command line) """
    out = subprocess.run(["pgrep", "-af", "ffmpeg"], capture_output=True, text=True).stdout
    return [line for line in out.splitlines() if path in line and flag in line]


def panel_for(path):
    win = app.window
    clip = next(c for c in win.clips if c.path == path)
    if win.panel is None or win.panel.clip is not clip:
        win.listbox.select_row(win.rows[clip.id])  # as a click on it does: the panel follows the selection
    assert win.panel is not None and win.panel.clip is clip
    return win.panel


def playing(p):
    return p.play_btn.get_icon_name() == PLAYING


def advancing(p, secs=0.6):
    """ the playhead moves on while it plays """
    a = p.position
    yield from sleep(secs)
    assert p.position > a + secs / 3, ("the playhead didn't move on", a, p.position)


def stopped_still(p):
    """ paused: the playhead stays put and the view settles on a sharp frame of where it is """
    yield from wait(lambda: not playing(p), 3, "the play button to show play")
    a = p.position
    yield from wait(lambda: p.view.paintable is not None or (p.view.texture is not None and not p.view.blank
                                                              and p.stills.is_current()),
                    5, "a still of the playhead's frame")
    yield from sleep(0.4)
    assert abs(p.position - a) < 1e-6, ("the playhead moved while paused", a, p.position)


def no_frame_play_left(path):
    yield from wait(lambda: not ffmpeg_on(path, "-re"), 3, "ffmpeg playing frames of {} to stop".format(path))


def fresh(p, play_ok=False, fallback=None):
    """ what is known about how the clip plays, as if it were just added """
    c = p.clip
    c.play_ok, c.play_fallback, c.play_failures = play_ok, fallback, 0
    c.trim_in, c.trim_out = 0.0, None
    p._sync_from_clip()
    p.seek(0.0)


# ----- the scenarios

def gstreamer_alone():
    """ known to play in real time: GStreamer plays it, pauses, seeks while playing and stops at the end """
    p = panel_for(SHORT)
    fresh(p, play_ok=True)
    p.toggle_play()
    yield from wait(lambda: playing(p) and p.position > 0.2, 5, "GStreamer to start")
    yield from advancing(p)
    p.toggle_play()
    yield from stopped_still(p)
    p.toggle_play()
    yield from wait(lambda: p.position > 1.0, 5, "playing on")
    p.seek(3.5)
    yield from sleep(0.3)
    assert 3.5 <= p.position < 4.5 and playing(p), ("a seek while playing goes on from there", p.position)
    yield from wait(lambda: not playing(p), 5, "the end of the clip")
    assert p.position >= p.clip.duration - 0.2, ("stopped before the end", p.position)


def frames_alone():
    """ GStreamer is too slow for it: ffmpeg's frames play (without sound), pause sharp, stop at the end """
    p = panel_for(LONG)
    fresh(p, fallback="too slow")
    p.toggle_play()
    yield from wait(lambda: ffmpeg_on(LONG, "-re"), 3, "ffmpeg to play the frames")
    yield from wait(lambda: playing(p) and p.position > 0.2, 5, "the frames to play")
    yield from advancing(p)
    p.toggle_play()
    yield from stopped_still(p)
    yield from no_frame_play_left(LONG)
    # to the end of a short kept part
    p.trim_out_spin.set_value(2.0)
    p.seek(1.2)
    p.toggle_play()
    yield from wait(lambda: not playing(p), 4, "the end of the kept part")
    assert 1.8 <= p.position <= 2.0, ("stopped at the end", p.position)
    yield from no_frame_play_left(LONG)


def frames_end_moved():
    """ the end is moved to just ahead of the playhead while the frames play: they stop there """
    p = panel_for(LONG)
    fresh(p, fallback="too slow")
    p.seek(2.0)
    p.toggle_play()
    yield from wait(lambda: playing(p) and p.position > 2.3, 5, "the frames to play")
    end = p.position + 0.4
    p.trim_out_spin.set_value(end)
    yield from wait(lambda: not playing(p), 3, "playing to stop at the new end")
    assert p.position <= end, ("played past the new end", p.position, end)
    yield from stopped_still(p)
    yield from no_frame_play_left(LONG)


def frames_paused_for_saving():
    """ saving pauses the editor (it is hidden while it saves): the frames stop too """
    p = panel_for(LONG)
    fresh(p, fallback="too slow")
    p.toggle_play()
    yield from wait(lambda: playing(p) and p.position > 0.2, 5, "the frames to play")
    p.pause()
    yield from no_frame_play_left(LONG)
    a = p.position
    yield from sleep(0.4)
    assert p.position == a and not playing(p), ("still playing after pause()", a, p.position)


def frames_with_sound():
    """ GStreamer has no decoder for its picture: the frames play, GStreamer only the sound """
    p = panel_for(LONG)
    fresh(p, fallback="no decoder")
    p.toggle_play()
    yield from wait(lambda: ffmpeg_on(LONG, "-re"), 3, "ffmpeg to play the frames")
    yield from wait(lambda: playing(p) and p.position > 0.2, 5, "the frames to play")
    yield from advancing(p)
    p.seek(5.0)  # a seek pauses them
    yield from stopped_still(p)
    yield from no_frame_play_left(LONG)
    assert 4.9 < p.position < 5.1, p.position


def on_trial():
    """ not known yet: the frames start at once and GStreamer is tried beside them. Here it keeps up, so it
    takes over; either way it plays on to the end and the trial is decided """
    p = panel_for(SHORT)
    fresh(p)
    p.toggle_play()
    yield from wait(lambda: playing(p) and p.position > 0.2, 5, "playing to start")
    yield from advancing(p)
    yield from wait(lambda: p.clip.play_ok or p.clip.play_failures, 5, "the trial to be decided")
    yield from wait(lambda: not playing(p), 6, "the end of the clip")
    assert p.position >= p.clip.duration - 0.2, ("stopped before the end", p.position)
    yield from no_frame_play_left(SHORT)


def another_clip_while_playing():
    """ showing another clip stops the one playing, and leaves no ffmpeg behind for it """
    p = panel_for(LONG)
    fresh(p, fallback="too slow")
    p.toggle_play()
    yield from wait(lambda: playing(p) and p.position > 0.2, 5, "the frames to play")
    q = panel_for(SHORT)
    assert q is not p
    yield from no_frame_play_left(LONG)
    yield from wait(lambda: not ffmpeg_on(LONG), 5, "every ffmpeg reading the clip shown before to stop")


def scrubbing():
    """ stepping and seeking while paused: each lands on a sharp still of its frame """
    p = panel_for(LONG)
    fresh(p, fallback="too slow")
    for t in (3.0, 7.5, 7.5 + 1 / 30, 12.0):
        p.seek(t)
        yield from stopped_still(p)
    p.step(1)
    yield from stopped_still(p)
    assert abs(p.position - (12.0 + 1 / 30)) < 1e-6, p.position


def stepping():
    """ stepping a frame at a time while paused: the frames around a still are decoded with it, so each step
    shows its frame at once, and stepping on keeps the next ones coming before they are needed """
    p = panel_for(LONG)
    fresh(p, fallback="too slow")
    st = p.stills

    def ready(t):
        where = st._where()
        k = st._frame_at(where[0], t) if where is not None else None
        return k is not None and st._find(st._key(where[0]), k)[0] == "have"

    def shown_at_once(what):
        assert p.view.paintable is None and p.view.texture is not None and not p.view.blank \
            and st.is_current(), (what + ": its frame wasn't shown at once", state())

    yield from wait(lambda: st.table() is not None, 10, "the times of the clip's frames")
    p.seek(6.0)
    yield from stopped_still(p)
    yield from wait(lambda: ready(6.0 + 2 / 30) and ready(6.0 - 2 / 30), 10, "the frames around the still")
    for back in (False, False, True, True):
        p.step(-1 if back else 1)
        shown_at_once("a step " + ("back" if back else "on"))
    for i in range(20):  # on, past the first run's frames: the next run comes in time
        p.step(1)
        yield from wait(lambda: st.is_current() and not p.view.blank, 5, "step {} shown".format(i))
        yield from wait(lambda: ready(p.position + 2 / 30), 5, "the frames after step {}".format(i))
    assert abs(p.position - (6.0 + 20 / 30)) < 1e-6, p.position
    # the frame shown is the one a seek there shows
    tex = p.view.texture
    st.runs = []
    st.request(force=True)  # (taken on its own, as when nothing was decoded around it)
    yield from wait(lambda: st.is_current() and p.view.texture is not tex and not p.view.blank, 5, "the still again")
    a, b = vc.Gdk.Texture.save_to_png_bytes(tex).get_data(), p.view.texture.save_to_png_bytes().get_data()
    assert a == b, "the frame stepped to isn't the one a seek there shows"


def stepping_uneven():
    """ where the frames are unevenly spaced (and one is missing), each step goes to the next frame, exactly,
    and shows it; the trim handles step by frames too """
    p = panel_for(VFR)
    fresh(p, fallback="too slow")
    st = p.stills
    yield from wait(lambda: st.table() is not None, 10, "the times of the clip's frames")
    table = st.table()
    yield from stopped_still(p)
    for k, n in [(k, 1) for k in range(1, len(table))] + [(k, -1) for k in range(len(table) - 2, 40, -1)]:
        p.step(n)
        assert p.position == table.times[k], ("the step didn't go to frame", k, p.position, table.times[k])
        yield from wait(lambda: st.is_current() and not p.view.blank and p.view.paintable is None, 5,
                        "frame {} shown".format(k))
    p.step(-3)
    assert p.position == table.times[38], (p.position, table.times[38])
    p.step(-1000)
    assert p.position == table.times[0], p.position
    # stepped to just after the missing frame: the picture is the one taken there on its own
    for _ in range(46):
        p.step(1)
    assert p.position == table.times[46], p.position
    yield from wait(lambda: st.is_current() and not p.view.blank, 5, "frame 46 shown")
    tex = p.view.texture
    st.runs = []
    st.request(force=True)
    yield from wait(lambda: p.view.texture is not tex and not p.view.blank, 5, "the still again")
    a, b = vc.Gdk.Texture.save_to_png_bytes(tex).get_data(), p.view.texture.save_to_png_bytes().get_data()
    assert a == b, "the frame stepped to isn't the one a seek there shows"
    # the trim handles: a frame on from frame 44 is frame 45; a frame back from the clip's end is the last
    assert p._trim_frame_step(table.times[44], 1) == table.times[45]
    assert p._trim_frame_step(p.clip.duration, -1) == table.times[-1]
    assert p._trim_frame_step(table.times[1], -5) == table.times[0]


def trimmed_end():
    """ playing a trimmed clip stops on the last frame of the kept part and shows it, never the frame after it
    (with GStreamer, and with ffmpeg's frames); End goes to that frame too """
    for path, how in ((SHORT, dict(play_ok=True)), (LONG, dict(fallback="too slow"))):
        p = panel_for(path)
        fresh(p, **how)
        st = p.stills
        yield from wait(lambda: st.table() is not None, 10, "the times of the clip's frames")
        table = st.table()
        p._set_trim(1.0, 2.0)  # the end on a frame: frame 60 is the first one after the kept part
        assert p._kept_bounds()[1] == table.times[59], (p._kept_bounds(), table.times[59])
        src = st.source()

        def png(k):
            data = vc.extract_rgb(p.caps, src[0], src[1], table.seek_time(k), src[2], src[3], vc.Job())
            return vc.rgb_texture(src[2], src[3], data).save_to_png_bytes().get_data()
        last, after = png(59), png(60)
        assert last != after
        p.seek(1.6)
        yield from stopped_still(p)
        p.toggle_play()
        yield from wait(lambda: playing(p), 5, "it to play")
        yield from wait(lambda: not playing(p), 5, "it to stop at the end of the kept part")
        yield from wait(lambda: p.view.paintable is None and p.view.texture is not None and st.is_current()
                        and not p.view.blank, 5, "the still at the end")
        yield from sleep(0.3)  # (a picture still on its way would come by now)
        assert p.position == table.times[59], (os.path.basename(path), p.position, table.times[59])
        shown = p.view.texture.save_to_png_bytes().get_data()
        assert shown != after, (os.path.basename(path), "it shows the frame after the kept part")
        assert shown == last, (os.path.basename(path), "it doesn't show the last frame of the kept part")
        p.seek(0.0)
        p.seek(p._out())  # (End)
        assert p.position == table.times[59], p.position
        p.clear_trim()


def tabs_and_time():
    """ the Stabilize tab has the Trim section and the settings; its button stabilizes the clip, which is then
    shown stabilized in every tab (with vid.stab); its Preview section picks as recorded, stabilized or side by side there
    (kept from clip to clip); the Split tab starts looking for cuts the first time it is shown; a trimmed
    clip's time counts from the start of the trim, the time in the whole video on hover """
    p = panel_for(SHORT)
    fresh(p)
    p.set_tab("stabilize")
    btns = p.preview_btns
    try:
        assert p.side_stack.get_visible_child_name() == "stabilize" and p.trim_box.get_parent() is p.stab_trim_slot
        assert p.view.editable and p.mode == "original" and btns["original"].get_active()
        assert not btns["stabilized"].get_sensitive() and not btns["compare"].get_sensitive()
        if p.caps.stab_method is not None:
            p.stab_btn.emit("clicked")
            assert p.clip.stab['enabled'] and p.mode == "stabilized", (p.clip.stab, p.mode)
            assert p.stab_btn.get_label() == "Stop Stabilizing" and btns["stabilized"].get_active()
            btns["original"].set_active(True)  # the Preview section: in the Stabilize tab only
            assert p.mode == "original" and app.window.stab_preview == "original"
            for tab in ("edit", "split"):  # stabilized in the others (deshake's small video: as recorded)
                p.set_tab(tab)
                assert p.mode == ("stabilized" if p.live_stab() else "original"), (tab, p.mode)
            p.set_tab("stabilize")
            assert p.mode == "original" and btns["original"].get_active()
            if p.live_stab():
                btns["compare"].set_active(True)
                assert p.mode == "compare" and p.view.compare and p.stab_shown()
                p.set_tab("edit")
                assert p.mode == "stabilized" and not p.view.compare
                p.set_tab("stabilize")
                assert p.mode == "compare" and p.view.compare
            else:
                assert not btns["compare"].get_sensitive()
            p.stab_btn.emit("clicked")
            assert not p.clip.stab['enabled'] and p.mode == "original" and p.stab_btn.get_label() == "Stabilize Clip"
            assert btns["original"].get_active() and not p.view.compare
            app.window.stab_preview = "stabilized"
        p.set_tab("edit")
        assert p.trim_box.get_parent() is p.trim_home and p.side_stack.get_visible_child_name() == "edit"
        assert p.mode == "original"
        p.set_tab("split")
        assert p.trim_box.get_parent() is p.split_tab.trim_slot
        st = p.split_tab.st
        assert st.analysis is not None and st.analysis.running, "the search didn't start by itself"
        st.stop_finding()
        yield from wait(lambda: not st.analysis.running, 10, "the search to stop")
        p.set_tab("edit")
        p.set_tab("split")  # (not the first time: it doesn't start again)
        assert not st.analysis.running
        p.set_tab("edit")

        p._set_trim(1.0, 3.0)
        p.seek(1.5)
        assert p.time_label.get_text() == "{} / {}".format(vc.fmt_time(0.5), vc.fmt_time(2.0)), \
            p.time_label.get_text()
        assert vc.fmt_time(1.5) in (p.time_label.get_tooltip_text() or ""), p.time_label.get_tooltip_text()
        p.seek(2.0)
        p.set_trim_in()  # (Use Current, by Start)
        assert abs(p.clip.trim_in - 2.0) < 1e-6 and p.time_label.get_text().startswith(vc.fmt_time(0.0)), \
            (p.clip.trim_in, p.time_label.get_text())
        p.clear_trim()
        assert p.time_label.get_tooltip_text() is None, p.time_label.get_tooltip_text()
    finally:
        p.set_tab("edit")
        p.clear_trim()


def start_cancelled():
    """ play pressed twice before GStreamer is ready: it doesn't start after all; paused (as saving does)
    while getting ready: the same """
    p = panel_for(SHORT)
    fresh(p, play_ok=True)
    p.player.release()  # (so it has to get ready again)
    p.toggle_play()
    p.toggle_play()
    yield from stopped_still(p)
    yield from sleep(1.0)
    assert not playing(p) and p.position == 0.0, ("it started after all", state())
    p.player.release()
    p.toggle_play()
    p.pause()
    yield from sleep(1.0)
    assert not playing(p) and p.position == 0.0, ("it started after pause()", state())


def stabilized():
    """ the stabilized preview: it plays; at its very end the still shows (not a checkerboard) """
    p = panel_for(SHORT)
    fresh(p, play_ok=True)
    if p.caps.stab_method is None:
        print("     (no stabilization in this ffmpeg: skipped)")
        return
    p.set_tab("stabilize")
    p.stab_btn.emit("clicked")  # (and it is shown stabilized)
    try:
        assert p.mode == "stabilized"
        yield from wait(lambda: p.clip.proxy_state == 'ready', 90, "the stabilized preview")
        yield from stopped_still(p)
        p.toggle_play()
        yield from wait(lambda: playing(p) and p.position > 0.3, 5, "the preview to play")
        yield from advancing(p)
        p.toggle_play()
        yield from wait(lambda: not playing(p), 3, "the preview to pause")
        out = p.clip.duration
        p.seek(out - 1 / 30)
        yield from stopped_still(p)
        p.seek(out)  # the same frame of the preview as the one before
        yield from sleep(0.5)  # (longer than a stale still takes to be blanked)
        yield from stopped_still(p)
    finally:
        p.stab_btn.emit("clicked")
        p.set_tab("edit")


def gray(png):
    """ a PNG picture as 160 x 120 gray values """
    out = subprocess.run([vc.shutil.which("ffmpeg"), "-v", "error", "-f", "png_pipe", "-i", "-", "-vf",
                          "scale=160:120,format=gray", "-f", "rawvideo", "-"],
                         input=png, capture_output=True, check=True).stdout
    assert len(out) == 160 * 120, len(out)
    return out


def drawn(p, left=False):
    """ the picture as the view draws it (stabilized or not), as gray() has it; side by side, the one at the
    right, or the one at the left """
    view = p.view
    snap = vc.Gtk.Snapshot()
    view.do_snapshot(snap)
    ox, oy, k = view._layout()
    iw = view.src_w * view.sar * k
    rect = vc.Graphene.Rect().init(ox - 12 - iw if left else ox, oy, iw, view.src_h * k)
    tex = view.get_native().get_renderer().render_texture(snap.to_node(), rect)
    return gray(tex.save_to_png_bytes().get_data())


def differ(a, b):
    """ how unlike two gray() pictures are, inside: clear of the labels drawn over the picture, and of the
    edges (vid.stab smears the frame's edge pixels into the empty edge; the view leaves it black) """
    inner = [y * 160 + x for y in range(12, 108) for x in range(16, 144)]
    return sum(abs(a[i] - b[i]) for i in inner) / len(inner)


def stabilized_view():
    """ with vid.stab, the stabilized view is the clip's frames moved as they are drawn: a frame looks as
    vidstabtransform makes it, also turned and mirrored, and no stabilized video is made """
    if app.caps.stab_method != "vidstab":
        print("     (no vid.stab in this ffmpeg: skipped)")
        return
    p = panel_for(SHAKY)
    fresh(p)
    c = p.clip
    c.stab.update(enabled=True, smoothing=10, zoom_mode="none", zoom=0, edges="black")
    p._sync_from_clip()
    p.set_tab("stabilize")  # (shown stabilized there)
    assert p.mode == "stabilized"
    try:
        for orient in ((0, False), (90, True)):
            if c.orient != orient:
                p.set_orientation(orient[0], orient[1], False)
                yield from wait(lambda: app.window.panel is not p, 5, "the panel for the turned clip")
                p = app.window.panel
                assert p.tab == "stabilize" and p.mode == "stabilized", (p.tab, p.mode)
            yield from wait(lambda: p._stab_moves() is not None, 60, "the stabilization")
            assert c.proxy.get('path') is None and p.player.media_path in (None, c.path), (c.proxy.keys(), p.player.media_path)
            yield from wait(lambda: p.stills.table() is not None, 10, "the times of the frames")
            k = 90
            p.seek(p.stills.table().times[k])
            yield from stopped_still(p)
            yield from sleep(0.2)
            assert p._stab_move() is not None
            trf = vc.stab_analysis_spec(c)['trf']
            # vid.stab's own smoothing, as the reference (the app saves with the view's moves: stab_filter)
            own = "vidstabtransform=input={}:smoothing={}:optzoom=0:zoom=0:crop=black:interpol=bicubic".format(
                vc.ff_quote(trf), c.stab['smoothing'])
            vf = ",".join(filter(None, [own, vc.orient_filter(c.orient),
                                        "select=eq(n\\,{})".format(k)]))
            want = subprocess.run([vc.shutil.which("ffmpeg"), "-v", "error", "-i", SHAKY, "-vf",
                                   vf + ",scale=160:120,format=gray", "-frames:v", "1", "-f", "rawvideo", "-"],
                                  capture_output=True, check=True).stdout
            got = drawn(p)
            p.preview_btns["original"].set_active(True)
            yield from sleep(0.2)
            plain = drawn(p)
            # side by side: as recorded at the left, stabilized at the right (as each is shown alone)
            p.preview_btns["compare"].set_active(True)
            yield from sleep(0.2)
            assert p.view.compare
            right, left = drawn(p), drawn(p, left=True)
            assert differ(right, got) < differ(right, plain) / 3, ("side by side, the right", orient,
                                                                   differ(right, got), differ(right, plain))
            assert differ(left, plain) < differ(left, got) / 3, ("side by side, the left", orient,
                                                                 differ(left, plain), differ(left, got))
            assert differ(got, want) < differ(plain, want) / 3, (orient, differ(got, want), differ(plain, want))
            p.preview_btns["stabilized"].set_active(True)
            yield from sleep(0.2)
    finally:
        p.set_tab("edit")
        p.set_orientation(0, False, False)
        yield from sleep(0.3)
        c.stab['enabled'] = False
        if app.window.panel is not None:
            app.window.panel._sync_from_clip()


def latest_only():
    """ a newer task (when asked to) or stop() cancels the running one, killing its process """
    for cancel_superseded in (True, False):
        worker = vc.LatestOnly("test", cancel_superseded=cancel_superseded)
        started, ran = [], []

        def task(job, n):
            started.append(n)
            t0 = time.monotonic()
            try:
                job.run(["sleep", "3"])
            finally:
                ran.append((n, time.monotonic() - t0))
        worker.request(lambda job: task(job, 1))
        yield from sleep(0.3)
        worker.request(lambda job: task(job, 2))
        yield from wait(lambda: ran, 4, "the first task to end")
        first = ran[0]
        assert first[0] == 1 and (first[1] < 1.0) == cancel_superseded, (cancel_superseded, ran)
        yield from wait(lambda: len(started) == 2, 4, "the second task to start")
        yield from sleep(0.2)
        worker.stop()
        yield from wait(lambda: len(ran) == 2, 1, "stop() to cancel the second")
        assert ran[1][1] < 1.0, ("stop() didn't cancel it", ran)


def split_tab():
    """ the Split tab: the search starts by itself; stopped part way, it carries on; a split point shows the three frames before it
    and the three from it on, sharp once they come, the playhead's side shaded; the arrow keys move it a frame; the pieces become clips
    in the list, each keeping the clip's settings; nothing of ffmpeg is left behind """
    cuts = vctest.media("cuts.mp4")
    win = app.window
    win.open_split(cuts)
    yield from wait(lambda: win.panel is not None and win.panel.clip.path == cuts and win.panel.tab == "split",
                    20, "the Split tab of cuts.mp4")
    p = win.panel
    tab, st = p.split_tab, p.split_tab.st
    # the search starts by itself, the first time the tab is shown
    assert st.analysis is not None and st.analysis.running, "the search didn't start by itself"
    assert tab.stop_btn.get_visible() and not tab.find_btn.get_visible(), "no Cancel while searching"
    st.stop_finding()
    yield from wait(lambda: not st.analysis.running, 10, "the search to stop")
    assert not st.analysis.done and tab.find_btn.get_label() == "Search the Rest", tab.find_btn.get_label()
    st.find()
    yield from wait(lambda: st.searched() and len(st.pieces) >= 3, 30, "the cuts")
    assert not tab.find_btn.get_visible()

    i = next(i for i, (t, k) in enumerate(st.cuts) if k == "auto")
    t0 = st.cuts[i][0]
    tab.on_select(i)

    def sharp():
        f = tab.strip.frames
        return len(f) == 6 and all(x[0] not in (None, False) and x[0].get_height() == tab.FRAME_PX for x in f)
    yield from wait(sharp, 15, "the six frames around the cut")
    assert tab.strip.frames[3][1] == vc.fmt_time(t0), (tab.strip.frames[3][1], t0)
    # the side the playhead is on is shaded: the cut's own frame and those after; moved before it, those before
    assert tab.strip.side == 1, tab.strip.side
    p.seek(t0 - 2 / 30)
    assert tab.strip.side == -1, tab.strip.side
    p.seek(t0)
    assert tab.strip.side == 1, tab.strip.side
    # the "N · M kept" count is as wide whatever its numbers, so ticking pieces leaves the side bar as it is
    natural = lambda: tab.pieces_title.measure(vc.Gtk.Orientation.HORIZONTAL, -1)[1]
    shown = tab.pieces_title.get_text()
    tab.pieces_title.set_text("1 · 1 kept")
    narrow = natural()
    tab.pieces_title.set_text("1234 · 1234 kept")
    assert natural() == narrow, (narrow, natural())
    tab.pieces_title.set_text(shown)
    tab.on_nudge(1)
    t1 = st.selected
    assert abs(t1 - t0 - 1 / 30) < 0.002, (t0, t1)
    yield from wait(lambda: any(abs(t - t1) < 1e-6 and k == "manual" for t, k in st.cuts) and
                    any(abs(a - t1) < 1e-6 for a, b in st.pieces), 5, "the piece to start a frame later")
    assert not any(abs(t - t0) < 1e-6 for t, k in st.shown), "the cut moved is still shown where it was"
    assert abs(p.position - t1) < 1e-6, (p.position, t1)
    assert p.timeline.marks, "no split points on the timeline"
    p.set_tab("edit")  # they aren't shown there, even when worked out again
    st.schedule_recompute(0)
    yield from sleep(0.3)
    assert not p.timeline.marks and p.view.crop is not None, (p.timeline.marks, p.view.crop)
    p.set_tab("split")
    assert p.timeline.marks and p.view.crop is None

    pieces = list(st.kept())
    count = len(win.clips)
    p.clip.crop = (10, 10, 400, 300)

    # exported as files: named after the video, each made as Export Video would make it
    out_dir = os.path.join(vctest.WORK, "editor-split")
    shutil.rmtree(out_dir, ignore_errors=True)
    os.makedirs(out_dir)
    win.out_dir, win.dir_auto = out_dir, False
    win.name_entry.set_text("pieces.mp4")
    win.name_auto = False
    yield from sleep(0.2)  # (the crop: the pieces are worked out again)
    assert tab.export_btn.get_sensitive(), tab.export_btn.get_tooltip_text()
    tab.export_btn.emit("clicked")
    assert st.save_job is not None and not win.combine_btn.get_sensitive(), "Export Video while exporting"
    yield from wait(lambda: st.save_job is None, 120, "the pieces to be exported")
    names = ["pieces-part-{:04d}.mp4".format(n) for n in range(1, len(pieces) + 1)]
    assert sorted(os.listdir(out_dir)) == names, (os.listdir(out_dir), st.save_note)
    assert win.combine_btn.get_sensitive()
    w, h = (vc.round_up_even(x) for x in win.output_size())
    for name, (a, b) in zip(names, pieces):
        out = subprocess.run(["ffprobe", "-v", "error", "-show_entries", "stream=codec_type,width,height:"
                              "format=duration", "-of", "default=nw=1", os.path.join(out_dir, name)],
                             capture_output=True, text=True).stdout
        info = dict(line.split("=", 1) for line in out.split())
        assert (int(info["width"]), int(info["height"])) == (w, h), (name, info, (w, h))
        assert "codec_type=audio" in out.split(), (name, out)
        assert abs(float(info["duration"]) - (b - a)) < 0.1, (name, info["duration"], b - a)

    whole_thumb = p.clip.thumb
    assert whole_thumb is not None and p.clip.thumb_fits()
    tab.make_btn.emit("clicked")
    yield from wait(lambda: len(win.clips) == count + len(pieces) - 1, 5, "the pieces in the list")
    made = [c for c in win.clips if c.path == cuts]
    got = [(c.trim_in, c.trim_out if c.trim_out is not None else c.duration) for c in made]
    assert all(abs(a - x) < 1e-6 and abs(b - y) < 1e-6 for (a, b), (x, y) in zip(got, pieces)), (got, pieces)
    assert all(c.crop == (10, 10, 400, 300) for c in made), [c.crop for c in made]
    assert win.panel.tab == "edit" and win.panel.clip is made[0]
    # the whole video's thumbnail (of another scene) isn't shown as a piece's picture while its frame comes;
    # each piece gets one of its own
    assert win.panel.view.texture is not whole_thumb and not made[-1].thumb_fits()
    yield from wait(lambda: all(c.thumb_fits() for c in made), 15, "each piece's own thumbnail")
    assert all(c.thumb is not whole_thumb for c in made)
    for c in made:
        win.remove_clip(c)
    yield from wait(lambda: not ffmpeg_on(cuts), 10, "ffmpeg reading cuts.mp4 to stop")


def hover_preview():
    """ hovering over the timeline: the frame under the pointer, enlarged, and the frames beside it come; in
    Frames mode, exactly the frame pointed at and its neighbours """
    p = panel_for(LONG)
    fresh(p, fallback="too slow")
    p._on_scrub_preview(6.0, 200)  # (what the timeline calls as the pointer moves over it)
    yield from wait(lambda: p.middle_frames.get(6.0) is not None, 10, "the enlarged frame")
    yield from wait(lambda: p.side_frames.get(5.0) is not None and p.side_frames.get(7.0) is not None, 10,
                    "the frames beside it")
    p._on_scrub_preview(12.0, 300)
    yield from wait(lambda: p.middle_frames.get(12.0) is not None, 10, "the enlarged frame, moved on")
    p._on_scrub_preview(None, 0)
    assert p.preview_at is None
    # in Frames mode: the very frame pointed at, numbered as the time boxes number it, and the frames right
    # before and after it
    yield from wait(lambda: p._frame_times()[1] is not None, 10, "the times of the clip's frames")
    table = p._frame_times()[1]
    vc.Units.frames = True
    try:
        t = (table.times[150] + table.times[151]) / 2  # between two frame starts: the later one is shown there
        k = table.at(t)
        # the frame it should show, made first (it holds up the main loop: not just before the next scenario)
        src, c = p.stills.source(), p.clip
        mh = vc.ScrubPreview.MIDDLE_PX
        mw = max(2, int(mh * c.vw * float(c.vsar) / c.vh))
        exact = vc.rgb_texture(mw, mh, vc.extract_rgb(p.caps, src[0], src[1], table.seek_time(k), mw, mh, vc.Job()))
        p._on_scrub_preview(t, 200)
        assert p.scrub_preview.middle[1] == "frame {}".format(k), p.scrub_preview.middle[1]
        yield from wait(lambda: p.middle_frames.get(("frame", k)) is not None, 10, "the frame pointed at")
        # (all six, so none is still being made when the next scenario starts)
        yield from wait(lambda: all(p.side_frames.get(("frame", j)) is not None for j in range(k - 3, k + 4) if j != k),
                        15, "the frames right before and after it")
        png = lambda tex: tex.save_to_png_bytes().get_data()
        assert png(p.middle_frames.get(("frame", k))) == png(exact), "not the frame pointed at"
        p._on_scrub_preview(None, 0)
        yield from sleep(1)  # (the next scenario times an animation in 20 ms ticks: the main loop settles first)
    finally:
        vc.Units.frames = False


def trim_zoom():
    """ a trim zooms the timeline to the kept part over a moment, not at once; the scrubber is one frame
    wide, unless a frame is too narrow to grab """
    p = panel_for(LONG)
    fresh(p, fallback="too slow")
    tl = p.timeline
    yield from wait(lambda: tl.get_mapped() and tl.get_width() > 0 and tl.zoom is None, 5, "the timeline shown")
    assert abs(2 * tl.box_half() - tl.GRAB) < 1e-6, ("600 frames: the box should be GRAB wide", tl.box_half())
    before = tl._layout()
    p._set_trim(5.0, 5.5)  # 15 frames
    assert tl.zoom is not None, "the trim didn't start a zoom"
    yield
    yield
    mid = tl._layout()
    assert mid != tl._target_layout() and mid != before, ("not part way through the zoom", before, mid)
    yield from wait(lambda: tl.zoom is None, 2, "the zoom to end")
    a, b, ka, kb, m, W = tl._layout()
    frame = (kb - ka) / ((b - a) * 30)
    assert abs(2 * m - frame) < 1e-6 and 2 * m > tl.GRAB, ("the box should be one frame wide", 2 * m, frame)
    p.clear_trim()
    yield from wait(lambda: tl.zoom is None, 2, "the zoom back out to end")
    assert abs(2 * tl.box_half() - tl.GRAB) < 1e-6, tl.box_half()


SCENARIOS = [latest_only, hover_preview, trim_zoom, split_tab, gstreamer_alone, frames_alone, frames_end_moved, frames_paused_for_saving, frames_with_sound,
             on_trial, another_clip_while_playing, scrubbing, stepping, stepping_uneven, trimmed_end, tabs_and_time, start_cancelled,
             stabilized, stabilized_view]


def driver():
    win = app.window
    # the window rebuilds the panel once it knows what ffmpeg can do: wait for that, not just for the check
    yield from wait(lambda: caps_ready and len(win.clips) == 4 and all(c.state == 'ok' for c in win.clips),
                    30, "the clips to be read")
    for scenario in SCENARIOS:
        try:
            yield from scenario()
            print("ok   " + scenario.__name__)
        except AssertionError as e:
            failures.append(scenario.__name__)
            print("FAIL {}: {}".format(scenario.__name__, e))
            p = win.panel
            if p is not None and playing(p):
                p.toggle_play()
            yield from sleep(0.5)
    app.quit()


steps = driver()


def tick():
    try:
        next(steps)
    except StopIteration:
        return False
    except Exception:
        import traceback
        traceback.print_exc()
        failures.append("exception")
        app.quit()
        return False
    return True


app.connect("activate", lambda a: GLib.timeout_add(20, tick))
app.run([])
exceptions = [line for line in logged if "EXCEPTION" in line or "Traceback" in line]
if exceptions:
    print("logged:", *exceptions[:5], sep="\n")
    failures.append("logged exceptions")
if failures:
    sys.exit("editor: FAILED " + ", ".join(failures))
print("editor: OK")
