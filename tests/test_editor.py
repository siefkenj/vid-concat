""" the clip editor's playback, driven in the real window: GStreamer alone, ffmpeg's frames alone, ffmpeg's
frames with GStreamer's sound, and GStreamer on trial beside them. Only what can be seen is checked (the
playhead, the play button, the picture, the ffmpeg processes left), so the code behind it can change.
Run under a display (xvfb-run). """
import json
import math
import os
import shutil
import subprocess
import sys
import threading
import time
import traceback

import vctest

vc = vctest.load()
GLib = vc.GLib
logged = []
vc.log = lambda *a: logged.append(" ".join(str(x) for x in a))

caps_ready = []  # the window has heard what ffmpeg and OpenCV can do (and rebuilt the panel for it)
_tracker_ready = vc.MainWindow.tracker_ready  # (after caps_ready)
vc.MainWindow.tracker_ready = lambda self: (_tracker_ready(self), caps_ready.append(True))
LONG, SHORT = vctest.media("long.mp4"), vctest.media("a.mp4")  # 20 s and 5 s, 30 fps, with sound
VFR = vctest.media("vfr.mp4")  # 3 s, about 30 fps, its frames unevenly spaced, one missing
SHAKY = vctest.media("shaky.mp4")  # 6 s, 640 x 480, the camera shaking hard
MOVING = vctest.media("moving.mp4")  # 4 s, 640 x 360: an orange square moving right along a wave
app = vc.App([LONG, SHORT, VFR, SHAKY], [])  # (MOVING is added by follow_object)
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


def children(widget):
    w = widget.get_first_child()
    while w is not None:
        yield w
        w = w.get_next_sibling()


def descendants(widget):
    for w in children(widget):
        yield w
        yield from descendants(w)


def find_widget(widget, pred):
    """ the first widget in `widget` (or itself) that pred is true of, or None """
    if pred(widget):
        return widget
    for w in children(widget):
        found = find_widget(w, pred)
        if found is not None:
            return found
    return None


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


def gstreamer_stuck():
    """ GStreamer never gets ready (seen on Ubuntu 22.04, saying nothing): after START_SECS, ffmpeg's frames
    play instead, both when it was known to play the clip and when it was on trial beside them """
    class Stuck(vc.Gtk.MediaStream):  # never prepared, no error
        pass

    made = vc.Gtk.MediaFile.new_for_filename
    vc.Gtk.MediaFile.new_for_filename = staticmethod(lambda path: Stuck())
    p = panel_for(SHORT)
    p.player.START_SECS = 1.0
    try:
        p.player.release()  # (the player it had from before)
        fresh(p, play_ok=True)
        p.toggle_play()
        assert p.player.state == p.player.STARTING
        yield from sleep(0.5)
        assert not ffmpeg_on(SHORT, "-re") and playing(p)  # (it waits for GStreamer a while)
        yield from wait(lambda: ffmpeg_on(SHORT, "-re"), 3, "ffmpeg to play the frames instead")
        yield from wait(lambda: playing(p) and p.position > 0.2, 5, "the frames to play")
        yield from advancing(p)
        c = p.clip
        assert not c.play_ok and c.play_failures == 1 and c.play_fallback is None, \
            (c.play_ok, c.play_failures, c.play_fallback)
        assert "wasn't ready after 1 seconds" in (p.player.banner or ""), p.player.banner
        assert p.player.media is None and p.player.start_timer is None
        p.toggle_play()
        yield from stopped_still(p)
        yield from no_frame_play_left(SHORT)
        # on trial: the frames go on alone, and it counts as a failure
        p.seek(0.0)
        p.toggle_play()
        assert p.player.state == p.player.TRIAL
        yield from wait(lambda: c.play_failures == 2, 3, "the trial to be decided")
        assert playing(p) and p.player.state == p.player.FRAMES and p.player.media is None, p.player.state
        yield from advancing(p)
        p.toggle_play()
        yield from stopped_still(p)
        yield from no_frame_play_left(SHORT)
    finally:
        vc.Gtk.MediaFile.new_for_filename = made
        p.player.release()
        del p.player.START_SECS  # (the class's again)
        fresh(p)


def no_flash_when_rebuilt():
    """ a video's panel shows no stand-in of another time while the frame at the playhead comes (its
    thumbnail is of a frame a little way in): the checkerboard, then that frame. Built again (once what
    ffmpeg can do is known, say), the panel goes on showing the frame it had, rather than starting over """
    p = panel_for(SHORT)
    fresh(p)
    yield from stopped_still(p)
    p.player.release()  # (a paused GStreamer picture isn't one to carry: a still of ffmpeg's is)
    p.stills.request(force=True)
    yield from wait(lambda: p.view.paintable is None and p.view.texture is not None and not p.view.blank
                    and p.stills.is_current(), 5, "a still of the playhead's frame")
    tex, win = p.view.texture, app.window
    assert tex is not None and p.clip.thumb is not None and tex is not p.clip.thumb
    win.show_panel(p.clip)
    q = win.panel
    assert q is not p and q.view.texture is tex and q.stills.is_current(), (q.view.texture, tex)
    yield from sleep(0.5)
    assert q.view.texture is tex and not q.view.blank  # (the same frame, so it isn't fetched again)
    win.show_panel(None)  # (shown afresh: nothing to carry)
    win.show_panel(q.clip)
    r = win.panel
    assert r.view.texture is None, "a video's thumbnail stood in for the frame at the playhead"
    yield from stopped_still(r)
    assert r.view.texture is not q.clip.thumb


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


def subtitles_tab():
    """ the Subtitles tab has the Trim section and the clip's subtitle files: added with their language guessed
    from their names (a file already there isn't added twice), each showing its line at the playhead and how many
    the trim keeps; its language and name can be changed, it can be made the default (the first file added is;
    one at a time), and it can be removed. The Edit tab and the clip's row in the list say which there are. """
    p = panel_for(SHORT)
    fresh(p)
    work = os.path.join(vctest.WORK, "editor-subtitles")
    shutil.rmtree(work, ignore_errors=True)
    os.makedirs(work)
    en, fr = os.path.join(work, "a.en.srt"), os.path.join(work, "a_French.srt")
    with open(en, "w", encoding="utf-8") as f:
        f.write("1\n00:00:01,000 --> 00:00:02,000\n<i>Hello</i> there\n\n2\n00:00:04,000 --> 00:00:04,500\nBye\n\n")
    with open(fr, "w", encoding="utf-8") as f:
        f.write("1\n00:00:01,000 --> 00:00:02,000\nBonjour\n\n")
    row = app.window.rows[p.clip.id]
    try:
        p.set_tab("subtitles")
        assert p.side_stack.get_visible_child_name() == "subtitles" and p.trim_box.get_parent() is p.subs_trim_slot
        p.add_subtitles([en, fr, en])
        assert p.clip.subtitles == ((en, "eng", "", True), (fr, "fra", "", False)), p.clip.subtitles
        checks = [w for w in descendants(p.subs_list) if isinstance(w, vc.Gtk.CheckButton)]
        assert [c.get_active() for c in checks] == [True, False] and checks[0].get_label() == "Make default subtitles"
        checks[1].set_active(True)  # (one default at a time)
        assert [sub[3] for sub in p.clip.subtitles] == [False, True], p.clip.subtitles
        checks = [w for w in descendants(p.subs_list) if isinstance(w, vc.Gtk.CheckButton)]
        assert [c.get_active() for c in checks] == [False, True]
        checks[1].set_active(False)  # (or none)
        assert [sub[3] for sub in p.clip.subtitles] == [False, False], p.clip.subtitles
        checks[0].set_active(True)
        assert p.subs_summary.get_text() == "English, French", p.subs_summary.get_text()
        yield from wait(lambda: "subtitles: English, French" in row.badge_list(), 3, "the row's badge")
        p.seek(1.5)
        yield from stopped_still(p)  # (the line is drawn over the picture: there is none until the frame comes)
        (en_info, en_now), (fr_info, fr_now) = p.sub_rows
        assert en_now.get_text() == "Hello there" and fr_now.get_text() == "Bonjour", \
            (en_now.get_text(), fr_now.get_text())
        assert en_info.get_text() == "2 lines", en_info.get_text()
        # a line with nothing to break at wraps in its own box, which scrolls: the side bar stays as it is
        box = en_now.get_ancestor(vc.Gtk.ScrolledWindow)
        side = box.get_parent().get_ancestor(vc.Gtk.ScrolledWindow)
        size = (side.get_width(), box.get_width(), box.get_height())
        en_now.set_text("W" * 400)
        yield from sleep(0.3)
        assert (side.get_width(), box.get_width(), box.get_height()) == size, \
            (size, side.get_width(), box.get_width(), box.get_height())
        assert box.get_vadjustment().get_upper() > box.get_height() + 100  # (it scrolls)
        p._refresh_subtitles()
        # over the picture too, as a player shows the default subtitles: white, outlined, at the bottom
        assert p._subtitle_now() == "<i>Hello</i> there", p._subtitle_now()
        if can_render():
            shown = drawn(p)
            hook, p.view.subtitle_at = p.view.subtitle_at, None
            try:
                bare = drawn(p)
            finally:
                p.view.subtitle_at = hook
            changed = [i for i in range(160 * 120) if abs(shown[i] - bare[i]) > 40]
            assert len(changed) > 30 and all(i // 160 >= 100 for i in changed), (len(changed), sorted(changed)[:5])
        p.seek(3.0)
        yield from sleep(0.1)
        assert en_now.get_text() == "Nothing at the playhead", en_now.get_text()
        assert p._subtitle_now() is None  # (nor over the picture)
        p._set_trim(0.5, 3.5)  # (the second line is cut off)
        assert en_info.get_text() == "2 lines, 1 in the kept part", en_info.get_text()
        # the language and the track's name
        dd = find_widget(p.subs_list, lambda w: isinstance(w, vc.Gtk.DropDown))
        # English is the list's first item (a quick pick, then a line, then every language)
        assert dd.get_selected() == 0 and dd.get_model().get_string(0) == "English" and dd.get_list_factory()
        assert dd.get_model().get_string(1) == "Unknown language" and p.SUB_LANGS.count("eng") == 2
        # the Add Subtitles and Transcribe buttons are below the files (and what the speech tools are doing)
        assert p.subs_list.get_next_sibling() is p.speech_box and not p.speech_box.get_visible()
        buttons = p.speech_box.get_next_sibling()  # (one above the other)
        assert [b.get_label() for b in children(buttons)] == ["Add Subtitles from File…", "Add Subtitles with AI…",
                                                              "Add Translation…", "View Side by Side…"]
        assert p.translate_btn.get_visible()  # (once there are subtitles)
        assert p.side_by_side_btn.get_sensitive()  # (two files)
        assert buttons.get_orientation() == vc.Gtk.Orientation.VERTICAL
        dd.set_selected(p.SUB_LANGS.index("deu"))
        assert p.clip.subtitles[0] == (en, "deu", "", True), p.clip.subtitles
        entry = find_widget(p.subs_list, lambda w: isinstance(w, vc.Gtk.Entry))
        assert entry.get_placeholder_text() == "German"
        entry.set_text("Commentary")
        assert p.clip.subtitles[0] == (en, "deu", "Commentary", True) and p.subs_summary.get_text() == "Commentary, French"
        # the timeline marks each file's lines in a lane of its own colour (a swatch of it beside the file's name);
        # over a lane, its name and line are told
        tl = p.timeline
        assert [(n, len(cues)) for n, cues in tl.subs] == [("Commentary (default)", 2), ("French", 1)], tl.subs
        assert len([w for w in descendants(p.subs_list) if isinstance(w, vc.Gtk.DrawingArea)]) == 2
        W, H = tl.get_width(), tl.get_height()
        top = H - 2 - 2 * tl.SUB_LANE
        assert tl._sub_lane_at(top + 1)[0] == "Commentary (default)" and tl._sub_lane_at(top + tl.SUB_LANE + 1)[0] == \
            "French" and tl._sub_lane_at(top - 2) is None
        p.seek(3.3)  # (the scrubber away from what is looked at)
        yield from sleep(0.1)
        if can_render():
            W, H, rgb = timeline_rgb(tl)
            lanes, tl.subs = tl.subs, []
            try:
                W, H, bare = timeline_rgb(tl)
            finally:
                tl.subs = lanes
            at = lambda img, t, y: tuple(img[(y * W + int(tl._x(t))) * 3:(y * W + int(tl._x(t))) * 3 + 3])
            line, gap, french = at(rgb, 1.5, top + 1), at(rgb, 2.6, top + 1), at(rgb, 1.5, top + tl.SUB_LANE + 1)
            assert line[2] > line[0] + 60 and line[2] > 150, line  # (blue: the first file's colour)
            # (nothing said: the lane's dark backing over the filmstrip)
            assert all(g <= b * 0.25 + 8 for g, b in zip(gap, at(bare, 2.6, top + 1))), (gap, at(bare, 2.6, top + 1))
            assert french[0] > 120 and french[2] > 150 and french[1] < french[2] - 30, french  # (purple)
        p.set_tab("edit")
        assert tl.subs == []  # (only in the Subtitles tab)
        p.set_tab("subtitles")
        assert len(tl.subs) == 2
        # viewed: its text, to read only, at the subtitle at the playhead
        p.seek(1.5)
        yield from sleep(0.1)
        find_widget(p.subs_list, lambda w: isinstance(w, vc.Gtk.Button) and
                    w.get_icon_name() == "system-search-symbolic").emit("clicked")
        yield from wait(lambda: window_titled("View Subtitles: a.en.srt"), 3, "the View Subtitles window")
        win = window_titled("View Subtitles: a.en.srt")
        tv = find_widget(win, lambda w: isinstance(w, vc.Gtk.TextView))
        labels = [w.get_label() for w in descendants(win) if isinstance(w, vc.Gtk.Button) and w.get_label()]
        assert not tv.get_editable() and labels == ["Go to Playhead", "Close"], labels
        b = tv.get_buffer()
        yield from wait(lambda: b.get_iter_at_mark(b.get_insert()).get_line() == 1, 2, "the playhead's subtitle")
        win.close()
        yield from wait(lambda: window_titled("View Subtitles") is None, 3, "the View Subtitles window closed")
        # every file side by side, a column each, a row for each of the default's lines with the others' lines
        # that overlap it; at the playhead's line; Find looks in them all; a double-click moves the playhead
        p.side_by_side_btn.emit("clicked")
        yield from wait(lambda: window_titled("Subtitles Side by Side"), 3, "the Side by Side window")
        win = window_titled("Subtitles Side by Side")
        cv = find_widget(win, lambda w: isinstance(w, vc.Gtk.ColumnView))
        cols = cv.get_columns()
        assert [cols.get_item(i).get_title() for i in range(cols.get_n_items())] == \
            ["Time", "Commentary (default)", "French"]
        sel = cv.get_model()
        assert sel.get_n_items() == 2
        yield from wait(lambda: sel.get_selected() == 0, 2, "the playhead's line selected")
        texts = [w.get_label() for w in descendants(cv) if isinstance(w, vc.Gtk.Label) and w.get_label()]
        assert "<i>Hello</i> there" in texts and "Bonjour" in texts and "0:01.00" in texts, texts
        search = find_widget(win, lambda w: isinstance(w, vc.Gtk.SearchEntry))
        search.set_text("bye")
        search.emit("activate")
        assert sel.get_selected() == 1
        search.set_text("nowhere")
        search.emit("activate")
        assert sel.get_selected() == 1 and "isn't in them" in find_widget(
            win, lambda w: isinstance(w, vc.Gtk.Label) and "isn't in them" in w.get_label()).get_label()
        cv.emit("activate", 0)
        assert abs(p.position - 1.0) < 1e-6, p.position
        win.close()
        yield from wait(lambda: window_titled("Subtitles Side by Side") is None, 3, "the window closed")
        # removed (its × button)
        remove = find_widget(p.subs_list, lambda w: isinstance(w, vc.Gtk.Button) and
                             w.get_icon_name() == "window-close-symbolic")
        remove.emit("clicked")
        assert p.clip.subtitles == ((fr, "fra", "", False),) and len(p.sub_rows) == 1, p.clip.subtitles
        assert not p.side_by_side_btn.get_sensitive()  # (one file: nothing to put beside it)
        p.set_tab("edit")
        assert p.trim_box.get_parent() is p.trim_home and p.subs_summary.get_text() == "French"
    finally:
        p.clip.subtitles = ()
        p.clip.emit(vc.ClipEvent.EDIT)
        p.set_tab("edit")
        p.clear_trim()
        shutil.rmtree(work, ignore_errors=True)


def window_titled(prefix):
    tops = vc.Gtk.Window.get_toplevels()
    for i in range(tops.get_n_items()):
        w = tops.get_item(i)
        if w.get_visible() and (w.get_title() or "").startswith(prefix):
            return w
    return None


def button_labelled(widget, text):
    return find_widget(widget, lambda w: isinstance(w, vc.Gtk.Button) and w.get_label() == text)


def speech_tools():
    """ the Subtitles tab's speech tools (the tools themselves stand in: test_speech.py tests them): Transcribe
    opens its window (what will be downloaded first, speakers detected, the languages there are translations
    into), then what they are doing shows below the files, with Cancel; what they make is added (a transcript and
    its translation, the translation the default). A
    file's ⋯ menu: Edit Text (find and replace, saved, marked edited), Lay Out Lines, Translate, Time to the
    Speech, Save As… (made here, it is only in RAM); each opens its window. When they fail, why shows, with Details and Dismiss (and what
    was made before is added); cancelled, it is as before. """
    p = panel_for(SHORT)
    fresh(p)
    registry = {"baseUrl": "http://127.0.0.1:9/", "models": {
        "en-fr": [{"releaseStatus": "Release", "files": {"model": {"path": "m", "uncompressedSize": 17 * 2**20}}}],
        "en-de": [{"releaseStatus": "Release Desktop", "files": {"model": {"path": "m"}}}],
        "fr-en": [{"releaseStatus": "Release", "files": {"model": {"path": "m"}}}]}}
    os.makedirs(vc.speech_dir("models", "translate"), exist_ok=True)
    vc.save_speech_settings(speakers=0, mode="verbatim")  # (as an earlier version kept them: speakers not told apart)
    with open(vc.speech_dir("models", "translate", "models.json"), "w") as f:
        json.dump(registry, f)  # (kept and fresh: not read from the network)
    gate, outcome, asked = threading.Event(), {}, []
    meta = {"version": 1, "kind": "speech", "lang": "en", "speakers": False,
            "words": [["Hello", 0.5, 0.9], ["there.", 0.9, 1.3], ["Bye.", 3.0, 3.5]]}

    def stand_in(job, clip, caps, req, progress, others=()):
        asked.append(req)
        progress(0.25, "Transcribing…")
        gate.wait(20)
        job.check()
        if outcome.get("error"):  # (a translation failing: the transcript made before it is added)
            e = vc.UserError("No speech was heard.", "what the worker said")
            kept = vc.new_subtitle_path(clip.path, "en")
            vc.make_speech_subtitles(kept, meta)
            e.made = [((kept, "eng", "", False), None)]
            outcome["kept"] = kept
            raise e
        path = vc.new_subtitle_path(clip.path, "en")
        vc.make_speech_subtitles(path, meta)
        out = [((path, "eng", "", False), None)]
        if req.get("translate"):
            tpath = vc.new_subtitle_path(clip.path, "fr")
            vc.make_speech_subtitles(tpath, dict(meta, lang="fr"))
            out.append(((tpath, "fra", "", True), None))
        progress(1.0, "Done")
        return out
    real = vc.run_speech_request
    vc.run_speech_request = stand_in
    made = translated = kept = None
    try:
        p.set_tab("subtitles")
        assert p.transcribe_btn.get_sensitive() and not p.speech_box.get_visible()
        p.transcribe_btn.emit("clicked")
        yield from wait(lambda: window_titled("Add Subtitles with AI"), 3, "the Add Subtitles with AI window")
        win = window_titled("Add Subtitles with AI")
        go = button_labelled(win, "Download and Transcribe")  # (nothing is downloaded yet)
        assert go is not None, [w.get_label() for w in descendants(win) if isinstance(w, vc.Gtk.Button)]
        assert find_widget(win, lambda w: isinstance(w, vc.Gtk.Label) and "First downloads" in w.get_text() and
                           w.get_visible())
        dds = [w for w in descendants(win) if isinstance(w, vc.Gtk.DropDown)]
        # (the speakers: detected, whatever was chosen before; how many speak is the video's)
        assert dds[-2].get_model().get_string(dds[-2].get_selected()) == "Auto-detect speakers"
        tr = dds[-1]
        names = [tr.get_model().get_string(i) for i in range(tr.get_model().get_n_items())]
        # (into English too: the language spoken is detected)
        assert names == ["Don't translate", "English", "French", "German"], names
        # a language Transcribe 2 doesn't hear picks Whisper; Transcribe 2 picked anyway, Whisper is used
        strings = lambda dd: [dd.get_model().get_string(i) for i in range(dd.get_model().get_n_items())]
        model_dd, lang_dd, mode_dd = dds[0], dds[1], dds[2]
        langs = strings(lang_dd)
        assert langs[0] == "Detect it" and "Russian" in langs and len(langs) == len(set(langs)), langs
        assert strings(model_dd)[2].startswith("Whisper large-v3 turbo: many more languages"), strings(model_dd)
        # (Transcribe 2 first, the default; then Nano)
        assert strings(model_dd)[0].startswith("Transcribe 2: most accurate") and \
            strings(model_dd)[1].startswith("Transcribe 2 Nano: faster"), strings(model_dd)
        assert model_dd.get_selected() == 0 and mode_dd.get_sensitive()
        lang_dd.set_selected(langs.index("Russian"))
        assert model_dd.get_selected() == 2 and not mode_dd.get_sensitive()
        note = lambda: " ".join(w.get_text() for w in descendants(win)
                                if isinstance(w, vc.Gtk.Label) and w.get_visible() and "First downloads" in w.get_text())
        assert "Whisper large-v3 turbo speech model" in note() and "doesn't hear" not in note(), note()
        model_dd.set_selected(0)
        assert "Transcribe 2 doesn't hear Russian: Whisper large-v3 turbo is used." in note(), note()
        assert not mode_dd.get_sensitive()
        lang_dd.set_selected(0)
        assert model_dd.get_selected() == 0 and mode_dd.get_sensitive() and "Whisper" not in note(), note()
        tr.set_selected(2)
        go.emit("clicked")
        yield from wait(lambda: p.speech_box.get_visible() and "25%" in p.speech_label.get_text(), 5,
                        "the speech tools at work")
        assert window_titled("Add Subtitles with AI") is None and asked[-1]["kind"] == "transcribe" and asked[-1]["translate"] == "fr"
        assert p.speech_label.get_text() == "Transcribing… 25%" and p.speech_cancel.get_label() == "Cancel"
        # (which device does it, when the worker says: on a line of its own, under how far it is)
        text = p.clip.speech_text
        p.clip.speech_text = "Transcribing…\tUsing CPU (for GPU 2.4 GB is needed but only 2.1 GB is available)"
        p._update_speech_status()
        assert p.speech_label.get_text() == \
            "Transcribing… 25%\nUsing CPU (for GPU 2.4 GB is needed but only 2.1 GB is available)", p.speech_label.get_text()
        p.clip.speech_text = text
        p._update_speech_status()
        assert not p.transcribe_btn.get_sensitive() and abs(p.speech_bar.get_fraction() - 0.25) < 1e-6
        assert vc.speech_settings()["translate"] == "fr"  # (the window's choices are kept for the next time)
        gate.set()
        yield from wait(lambda: p.clip.subtitles, 5, "the transcript added")
        made, translated = p.clip.subtitles[0][0], p.clip.subtitles[1][0]
        # (both: the translation is the default)
        assert p.clip.subtitles == ((made, "eng", "", False), (translated, "fra", "", True)), p.clip.subtitles
        assert not p.speech_box.get_visible()
        assert p.transcribe_btn.get_sensitive() and p.sub_rows[0][0].get_text() == "2 lines", p.sub_rows[0][0].get_text()
        # its ⋯ menu
        more = find_widget(p.subs_list, lambda w: isinstance(w, vc.Gtk.MenuButton))
        items = [b.get_label() for b in descendants(more.get_popover()) if isinstance(b, vc.Gtk.Button)]
        assert items == ["Edit Text…", "Lay Out Lines…", "Translate…", "Time to the Speech…", "Save As…"], items
        # (made here, it is only in RAM: Save As… keeps a copy where you like)
        dest, asked_name = os.path.join(vctest.WORK, "kept.srt"), []
        real_pick, vc.pick_save_path = vc.pick_save_path, lambda parent, title, name, start, cb: (
            asked_name.append((title, name, start)), cb(dest))
        try:
            button_labelled(more.get_popover(), "Save As…").emit("clicked")
        finally:
            vc.pick_save_path = real_pick
        assert asked_name == [("Save Subtitles As", "a.en.srt", os.path.dirname(p.clip.path))], asked_name
        assert open(dest, "rb").read() == open(made, "rb").read()
        os.remove(dest)
        button_labelled(more.get_popover(), "Edit Text…").emit("clicked")
        yield from wait(lambda: window_titled("Edit Text"), 3, "the Edit Text window")
        win = window_titled("Edit Text")
        find = find_widget(win, lambda w: isinstance(w, vc.Gtk.SearchEntry))
        find.set_text("hello")
        find_widget(win, lambda w: isinstance(w, vc.Gtk.Entry) and w.get_placeholder_text() == "Replace with") \
            .set_text("Hi")
        button_labelled(win, "Replace All").emit("clicked")
        button_labelled(win, "Save").emit("clicked")
        yield from wait(lambda: window_titled("Edit Text") is None, 3, "the Edit Text window closed")
        assert [c[2] for c in vc.read_srt(made)] == ["Hi there.", "Bye."] and vc.subtitle_meta(made)["edited"]
        for item, title, go_label in (("Lay Out Lines…", "Lay Out Lines", "Lay Out"),
                                      ("Translate…", "Translate", "Download and Translate"),
                                      ("Time to the Speech…", "Time to the Speech", "Download and Time Them")):
            more = find_widget(p.subs_list, lambda w: isinstance(w, vc.Gtk.MenuButton))
            button_labelled(more.get_popover(), item).emit("clicked")
            yield from wait(lambda: window_titled(title), 3, "the {} window".format(title))
            win = window_titled(title)
            assert button_labelled(win, go_label), (title, [w.get_label() for w in descendants(win)
                                                            if isinstance(w, vc.Gtk.Button)])
            if title == "Lay Out Lines":  # (it was edited: those changes would be lost)
                assert find_widget(win, lambda w: isinstance(w, vc.Gtk.Label) and "will be lost" in w.get_text())
            win.close()
            yield from wait(lambda: window_titled(title) is None, 3, "the {} window closed".format(title))
        # Add Translation: from any of the files (the default first), into English unless they are in English
        assert p.translate_btn.get_visible() and p.translate_btn.get_sensitive()
        p.translate_btn.emit("clicked")
        yield from wait(lambda: window_titled("Translate"), 3, "the Translate window")
        win = window_titled("Translate")
        from_dd, to_dd = [w for w in descendants(win) if isinstance(w, vc.Gtk.DropDown)]
        strings = lambda dd: [dd.get_model().get_string(i) for i in range(dd.get_model().get_n_items())]
        assert strings(from_dd) == ["English", "French (default)"] and from_dd.get_selected() == 1, strings(from_dd)
        yield from wait(lambda: strings(to_dd) != ["…"], 3, "the languages to translate into")
        assert strings(to_dd) == ["English", "German"] and to_dd.get_selected() == 0, strings(to_dd)
        from_dd.set_selected(0)  # (from English: the language picked last time)
        assert strings(to_dd) == ["French", "German"] and to_dd.get_selected() == 0, strings(to_dd)
        from_dd.set_selected(1)
        started, real_start = [], app.start_speech
        app.start_speech = lambda clip, req: started.append(req)
        try:
            button_labelled(win, "Download and Translate").emit("clicked")
        finally:
            app.start_speech = real_start
        assert started == [{"kind": "translate", "source": translated, "lang": "fra", "to": "en"}], started
        yield from wait(lambda: window_titled("Translate") is None, 3, "the Translate window closed")
        # failed: why, Details, Dismiss
        gate.clear()
        outcome["error"] = True
        app.start_speech(p.clip, {"kind": "transcribe"})
        yield from wait(lambda: p.speech_box.get_visible(), 3, "the speech tools at work")
        gate.set()
        yield from wait(lambda: p.clip.speech_state == "error", 5, "the speech tools failing")
        assert p.speech_label.get_text() == "No speech was heard." and p.speech_details.get_visible()
        assert p.speech_cancel.get_label() == "Dismiss" and not p.speech_bar.get_visible()
        p.speech_cancel.emit("clicked")
        assert not p.speech_box.get_visible() and len(p.clip.subtitles) == 3 and \
            p.clip.subtitles[2] == (outcome["kept"], "eng", "", False), p.clip.subtitles
        kept = outcome["kept"]
        # cancelled: nothing added
        gate.clear()
        outcome.clear()
        app.start_speech(p.clip, {"kind": "transcribe"})
        yield from wait(lambda: "25%" in p.speech_label.get_text() and p.speech_box.get_visible(), 3,
                        "the speech tools at work")
        p.speech_cancel.emit("clicked")
        assert not p.speech_box.get_visible() and p.clip.speech_job is None and p.transcribe_btn.get_sensitive()
        gate.set()
        yield from sleep(0.3)
        assert len(p.clip.subtitles) == 3 and p.clip.speech_state == "off", p.clip.subtitles
    finally:
        gate.set()
        vc.run_speech_request = real
        for title in ("Add Subtitles with AI", "Edit Text", "Lay Out Lines", "Translate", "Time to the Speech"):
            w = window_titled(title)
            if w is not None:
                w.destroy()
        p.clip.subtitles = ()
        p.clip.emit(vc.ClipEvent.EDIT)
        p.set_tab("edit")
        for path in (made, translated, kept):
            for f in ((path, vc.subtitle_meta_path(path)) if path else ()):
                if os.path.exists(f):
                    os.remove(f)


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


def can_render():
    """ whether PyGObject can hand what a widget draws (a render node) back to GTK, to read its pixels:
    not before it knew GTK's render nodes (PyGObject 3.42, Ubuntu 22.04's). Without, what is drawn isn't
    checked (only what decides it) """
    ok = any(c.__name__ == "Fundamental" for c in vc.Gsk.RenderNode.__mro__)
    if not ok and not getattr(can_render, "told", False):
        can_render.told = True
        print("     (PyGObject {} can't render a widget's drawing to read it: what is drawn isn't checked)".format(
            __import__("gi").__version__))
    return ok


def timeline_rgb(tl):
    """ the timeline as it draws itself: (width, height, rgb24 bytes) """
    snap = vc.Gtk.Snapshot()
    tl.do_snapshot(snap)
    W, H = tl.get_width(), tl.get_height()
    tex = tl.get_native().get_renderer().render_texture(snap.to_node(), vc.Graphene.Rect().init(0, 0, W, H))
    out = subprocess.run([vc.shutil.which("ffmpeg"), "-v", "error", "-f", "png_pipe", "-i", "-", "-f", "rawvideo",
                          "-pix_fmt", "rgb24", "-"], input=tex.save_to_png_bytes().get_data(), capture_output=True,
                         check=True).stdout
    assert len(out) == W * H * 3, (len(out), W, H)
    return W, H, out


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
            if not can_render():
                continue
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


def square_at(t):
    """ where the middle of the orange square in moving.mp4 is at time t, in its pixels (see test_follow) """
    return (int(40 + 120 * t) & ~1) + 24, (int(156 + 90 * math.sin(1.5 * t)) & ~1) + 24


def bright_middle(picture):
    """ the middle of what is bright in a gray() picture (the square; and the box drawn around it), as fractions
    of it: clear of the crop's outline and handles at its edges, and the labels """
    xs = ys = n = 0
    for y in range(10, 100):
        for x in range(10, 150):
            if picture[y * 160 + x] > 130:
                xs, ys, n = xs + x + 0.5, ys + y + 0.5, n + 1
    assert n > 5, "nothing bright in the picture"
    return xs / n / 160, ys / n / 120


def opencv_download():
    """ without OpenCV, following an object says so, with Download OpenCV: it gets it into the tools'
    environment (a stand-in here), showing how far it is. Failing, it says why, with Try Again; once it works,
    the panel is built again, able to follow """
    caps, win = app.caps, app.window
    saved, stab = (caps.tracker, caps.tracker_problem), None
    real_setup = vc.setup_speech
    gate, asked, outcome = threading.Event(), [], {}

    def setup(job, parts, model=None, translations=(), progress=None):
        asked.append(parts)
        progress(0.5, "Installing numpy, opencv-contrib-python-headless…")
        gate.wait(5)
        if outcome.get("fail"):
            raise vc.UserError("no network")

    def check(job):
        caps.tracker, caps.tracker_problem = saved
    vc.setup_speech, caps.check_tracker = setup, check
    caps.tracker, caps.tracker_problem = None, "no OpenCV for Python: No module named 'cv2'"
    p = panel_for(SHORT)
    fresh(p)
    stab = dict(p.clip.stab)
    try:
        p.set_tab("stabilize")
        p.purpose_btns["follow"].set_active(True)
        p.set_marking(False)
        p._update_follow_status()
        assert p.opencv_btn.get_visible() and p.opencv_btn.get_label() == "Download OpenCV"
        assert p.stab_status.get_text().startswith("Following an object needs OpenCV"), p.stab_status.get_text()
        assert "Download OpenCV gets it" in p.follow_hint.get_text(), p.follow_hint.get_text()
        outcome["fail"] = True
        p.opencv_btn.emit("clicked")
        yield from wait(lambda: p.stab_status.get_text() == "Downloading OpenCV… 50%", 3, "the download under way")
        assert not p.opencv_btn.get_visible() and p.stab_bar.get_visible()
        gate.set()
        yield from wait(lambda: app.opencv is not None and app.opencv['job'] is None, 5, "the download to fail")
        assert p.opencv_btn.get_visible() and p.opencv_btn.get_label() == "Try Again"
        assert "no network" in p.follow_hint.get_text(), p.follow_hint.get_text()
        gate.clear()
        outcome["fail"] = False
        p.opencv_btn.emit("clicked")
        gate.set()
        yield from wait(lambda: app.opencv is None and win.panel is not p, 5, "the panel built again")
        q = win.panel
        assert asked == [["opencv"], ["opencv"]] and caps.tracker == saved[0] and not q.opencv_btn.get_visible()
    finally:
        vc.setup_speech = real_setup
        del caps.check_tracker  # (the class's again)
        caps.tracker, caps.tracker_problem = saved
        app.opencv = None
        gate.set()
        q = panel_for(SHORT)
        if stab is not None:
            q.clip.stab = stab
        q.set_tab("edit")
        win.show_panel(q.clip)


def follow_object():
    """ following an object: Follow Object asks for it to be marked; a box drawn around it marks it (on the
    frame shown), and it is tracked. The picture then keeps it in the middle, the timeline shows the mark, the
    box goes with it, and the list says so; it says where it was lost, also in a panel made again. Picking
    Follow Object stops a stabilized clip until something is marked. Splitting the clip marks the second piece
    where the track has it; removing the last mark stops following. """
    if not app.caps.can_follow:
        print("     (can't follow an object here: {}; skipped)".format(app.caps.follow_problem().split(chr(10))[0]))
        return
    win = app.window
    win.add_paths([MOVING])  # (only now: another clip in the list would change how the others are laid out)
    yield from wait(lambda: any(c.path == MOVING and c.state == 'ok' for c in win.clips), 10, "moving.mp4 read")
    p = panel_for(MOVING)
    fresh(p)
    c = p.clip
    win.stab_preview = "original"  # (a mark shows it followed)
    p.set_tab("stabilize")
    try:
        # stabilized, then M (Follow Object) and Esc, nothing marked: it is neither stabilized nor followed
        p.stab_btn.emit("clicked")
        assert c.stab['mode'] == 'steady' and c.stab['enabled'], c.stab
        p.set_marking(True)
        assert c.stab['mode'] == 'follow' and not c.stab['enabled'] and not c.following, c.stab
        p.set_marking(False)
        p.purpose_btns["steady"].set_active(True)
        p.stab_btn.emit("clicked")
        assert c.stab['mode'] == 'steady' and c.stab['enabled'], c.stab
        p.purpose_btns["follow"].set_active(True)
        assert c.stab['mode'] == 'follow' and p.marking and p.view.marking and p.mode == "original", \
            (c.stab['mode'], p.marking, p.mode)
        assert not c.stab['enabled'] and "Drag a box" in p.stab_status.get_text(), p.stab_status.get_text()
        p.set_marking(False)  # (Esc)
        assert not p.marking and not p.view.marking
        p.stab_btn.emit("clicked")  # Follow Object, with nothing marked yet: marking again
        assert p.marking and not c.stab['enabled']
        # the playhead between two frames' starts (a click on the timeline puts it anywhere): the still is of
        # the first frame from there on, and that is the frame marked
        p.seek(1.01)
        yield from stopped_still(p)
        x, y = square_at(31 / 30)
        p.view.on_mark(x - 30, y - 30, x + 30, y + 30)  # as a drag around it on the picture does
        assert not p.marking and c.stab['enabled'] and c.following, (p.marking, c.stab)
        (t, bx, by, bw, bh), = c.stab['track']
        assert abs(t - 31 / 30) < 1e-4 and abs((bx + bw / 2) * 640 - x) < 1 and abs((by + bh / 2) * 360 - y) < 1, \
            c.stab['track']
        assert p.timeline.marks == [(t, "track")], p.timeline.marks
        yield from wait(lambda: p._stab_moves() is not None and c.stab_state == 'ready', 60, "the object tracked")
        assert p.mode == "stabilized" and "Following the object" in p.stab_status.get_text(), \
            (p.mode, p.stab_status.get_text())
        assert "following an object" in app.window.rows[c.id].badges.get_text()
        assert p._track_box()[4] == "mark"  # (on the marked frame: the mark)
        for t in (0.5, 3.0):  # before the mark (tracked backwards) and after it
            p.seek(t)
            yield from stopped_still(p)
            yield from sleep(0.2)
            box = p._track_box()
            sx, sy = square_at(t)
            assert box and box[4] == "tracked", box
            assert math.hypot((box[0] + box[2]) / 2 - sx, (box[1] + box[3]) / 2 - sy) < 6, (t, box, (sx, sy))
            if not can_render():
                continue
            mx, my = bright_middle(drawn(p))
            assert abs(mx - 0.5) < 0.03 and abs(my - 0.5) < 0.03, ("not in the middle", t, mx, my)
            p.preview_btns["original"].set_active(True)
            yield from sleep(0.2)
            mx, my = bright_middle(drawn(p))
            assert abs(mx - sx / 640) < 0.03 and abs(my - sy / 360) < 0.03, ("as recorded", t, mx, my, sx, sy)
            p.preview_btns["stabilized"].set_active(True)
            yield from sleep(0.1)
        # where it was lost (here, as if it were lost for a while): on the timeline and in the list, also in
        # a panel made again for the clip, with the track there already
        boxes = c.proxy['boxes']
        c.proxy['boxes'] = boxes[:10] + [None] * 10 + boxes[20:]
        try:
            win.show_panel(c)
            p = win.panel
            assert p.tab == "stabilize" and len(p.lost_spans) == 1 and p.timeline.lost == p.lost_spans, \
                (p.tab, p.lost_spans, p.timeline.lost)
            yield from sleep(0.1)  # (the list is filled when idle)
            texts = [w.get_first_child().get_text() for w in children(p.marks_list)]
            assert len(texts) == 2 and texts[1].startswith("Lost"), texts
        finally:
            c.proxy['boxes'] = boxes
        # split in two: the second piece has no mark of its own, so it gets one where the track has the object
        win.break_clip(c, [(0.0, 2.0), (2.0, c.duration)])
        piece = next(n for n in win.clips if n.path == MOVING and n is not c)
        try:
            (t2, *box2), = vc.track_marks(piece)
            sx, sy = square_at(2.0)
            assert abs(t2 - 2.0) < 1e-6 and abs((box2[0] + box2[2] / 2) * 640 - sx) < 6, (t2, box2, sx)
            assert piece.following and vc.track_marks(c) == [c.stab['track'][0]]
        finally:
            win.remove_clip(piece)
        p = panel_for(MOVING)
        p.set_tab("stabilize")
        # the mark removed: it stops following
        p._remove_mark(c.stab['track'][0][0])
        assert not c.stab['enabled'] and not c.stab['track'] and p.mode == "original", (c.stab, p.mode)
        assert p.timeline.marks == [], p.timeline.marks
    finally:
        if win.panel is not None:
            win.panel.set_tab("edit")
        win.remove_clip(c)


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


def picture_panel():
    """ a picture's panel (it has no Stabilize tab) goes, as when another clip is shown or the panel is made
    again once ffmpeg's abilities are known, without an error """
    pic = vctest.media("pic.jpg")
    win = app.window
    win.add_paths([pic])
    yield from wait(lambda: any(c.path == pic and c.state == 'ok' for c in win.clips), 10, "pic.jpg read")
    c = next(c for c in win.clips if c.path == pic)
    try:
        # its row's tooltip, and a video's: everything in full, the name first, as Pango markup
        for clip, want in ((c, ["Still image", "4032×3024"]), (next(x for x in win.clips if x.path == LONG),
                                                                ["30 fps", "with sound", "H264"])):
            markup = win.rows[clip.id].tooltip_markup()
            ok, attrs, text, accel = vc.Pango.parse_markup(markup, -1, "\0")
            lines = text.split("\n")
            assert lines[:2] == [clip.name, os.path.dirname(clip.path)], lines
            assert all(w in text for w in want), (want, text)
        p = panel_for(pic)
        assert p.clip.is_image
        win.show_panel(c)  # (made again: the one before is disposed)
        assert win.panel is not p and win.panel.clip is c
        yield from sleep(0.2)
        panel_for(LONG)
    finally:
        win.remove_clip(c)
    yield from sleep(0.2)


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
    # so is the row of Make buttons (it can be the widest thing in the side bar), and as wide while saving
    label = tab.make_btn.get_label()
    widths = set()
    for text in ("Make 1 Clip", "Make 0 Clips", "Make 13 Clips", "Make 999 Clips"):
        tab.make_btn.set_label(text)
        widths.add(tab.foot.measure(vc.Gtk.Orientation.HORIZONTAL, -1)[1])
    tab.foot.set_visible_child_name("saving")
    widths.add(tab.foot.measure(vc.Gtk.Orientation.HORIZONTAL, -1)[1])
    tab.foot.set_visible_child_name("ready")
    tab.make_btn.set_label(label)
    assert len(widths) == 1, widths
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
    names = ["pieces-part-{:04d}.mkv".format(n) for n in range(1, len(pieces) + 1)]  # (saved as .mkv)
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


def split_list_keys():
    """ the Split tab's list of pieces: a piece clicked, ← and → move the split point it starts at (the one
    whose frames are shown) a frame, Shift 10; the first piece starts at none. Its arrows join it with the
    piece before or after it (not the first with one before, nor the last with one after), and the piece
    they make is selected. """
    cuts = vctest.media("cuts.mp4")
    win = app.window
    win.open_split(cuts)
    yield from wait(lambda: win.panel is not None and win.panel.clip.path == cuts and win.panel.tab == "split",
                    20, "the Split tab of cuts.mp4")
    p = win.panel
    c = p.clip
    tab, st = p.split_tab, p.split_tab.st
    Gdk = vc.Gdk
    starts = lambda: [a for a, b in tab.pieces]
    try:
        yield from wait(lambda: st.searched() and len(st.pieces) == 4, 30, "the cuts")
        tab.selection.set_selected(1)  # (a click on the second piece)
        a = tab.pieces[1][0]
        i = tab.shown_split()
        assert i is not None and abs(st.shown[i][0] - a) < 1e-3, (i, a, st.shown)
        assert tab._list_key(None, Gdk.KEY_Right, 0, 0)
        yield from wait(lambda: any(abs(x - a - 1 / 30) < 2e-3 for x in starts()), 5, "the piece a frame later")
        a1 = tab._selected_piece()[0]
        assert abs(a1 - a - 1 / 30) < 2e-3 and abs(p.position - a1) < 1e-6, (a, a1, p.position)
        assert tab._list_key(None, Gdk.KEY_Left, 0, Gdk.ModifierType.SHIFT_MASK)
        yield from wait(lambda: any(abs(x - a1 + 10 / 30) < 2e-3 for x in starts()), 5, "the piece 10 frames earlier")
        assert abs(tab._selected_piece()[0] - (a1 - 10 / 30)) < 2e-3, tab._selected_piece()
        assert not tab._list_key(None, Gdk.KEY_Up, 0, 0)  # (the list's own: to the piece above)
        before = list(tab.pieces)
        tab.selection.set_selected(0)  # the first piece: no split point to move
        yield from sleep(0.1)
        position = p.position
        assert tab._list_key(None, Gdk.KEY_Right, 0, 0)  # (taken, so the playhead doesn't move instead)
        yield from sleep(0.3)
        assert tab.pieces == before and p.position == position, (tab.pieces, before)

        # the first piece can't be joined with one before it, nor the last with one after it
        yield from sleep(0.2)
        first, last = tab.bound[tab.pieces[0]], tab.bound[tab.pieces[-1]]
        assert not first.join_before.get_sensitive() and first.join_after.get_sensitive()
        assert last.join_before.get_sensitive() and not last.join_after.get_sensitive()
        # the second with the first: one piece from the start to the second's end, selected
        p1, p2, p3 = tab.pieces[:3]
        tab.bound[p2].join_before.emit("clicked")
        yield from wait(lambda: len(tab.pieces) == 3, 5, "two pieces joined")
        assert tab.pieces[0] == (p1[0], p2[1]) and tab._selected_piece() == tab.pieces[0], \
            (tab.pieces, tab._selected_piece())
        # that one with the one after it: the cut there (found) is left out, not lost
        tab.join(tab.pieces[0], before=False)
        yield from wait(lambda: len(tab.pieces) == 2, 5, "joined with the next")
        assert tab.pieces[0] == (p1[0], p3[1]) and tab._selected_piece() == tab.pieces[0], tab.pieces
        assert any(abs(t - p3[0]) < 1e-3 and k == "off" for t, k in st.cuts), st.cuts

        # a list long enough to scroll, scrolled to its end, a row there with the focus: joining, and moving
        # a split point, leave it where it was (GTK takes a list whose focused row goes back to the top),
        # the piece selected in sight, the keys with the list
        for t in (0.5, 1.0, 1.5, 2.0, 2.5, 3.5, 4.0, 4.5, 6.0, 6.5, 8.0, 9.0):
            st.place(t)
        yield from wait(lambda: len(tab.pieces) >= 12, 5, "more pieces")
        adj = tab.piece_view.get_parent().get_vadjustment()
        tab.scroller.get_vadjustment().set_value(1e6)  # (the side bar to its end: the list in sight)
        yield from sleep(0.3)
        assert adj.get_upper() > adj.get_page_size() + 100, "the list doesn't scroll"

        def in_list():
            f = p.get_root().get_focus()
            return f is not None and f.is_ancestor(tab.piece_view)

        def in_sight():
            k = tab.selection.get_selected()
            row = adj.get_upper() / len(tab.pieces)
            return adj.get_value() - 1 <= k * row and (k + 1) * row <= adj.get_value() + adj.get_page_size() + 1

        adj.set_value(adj.get_upper())
        yield from sleep(0.3)
        tab.selection.set_selected(len(tab.pieces) - 1)
        tab.bound[tab.pieces[-1]].get_parent().grab_focus()  # (as a click on the row gives it)
        yield from sleep(0.2)
        assert in_list()
        for step in ("join", "right", "join"):
            n, top = len(tab.pieces), adj.get_upper() - adj.get_page_size()
            if step == "join":
                tab.bound[tab._selected_piece()].join_before.emit("clicked")
                yield from wait(lambda: len(tab.pieces) == n - 1 and tab._selected_piece() is not None, 5, "joined")
            else:
                assert tab._list_key(None, Gdk.KEY_Right, 0, 0)
                yield from wait(lambda: tab._selected_piece() is not None and tab.pieces != before, 5, "moved")
            yield from sleep(0.3)
            assert adj.get_value() > top - 2 * adj.get_upper() / n, (step, "the list scrolled", adj.get_value(), top)
            assert in_list() and in_sight(), (step, p.get_root().get_focus(), adj.get_value())
            before = list(tab.pieces)

        # a piece of the list coming back further on (a split point gone, another after it): every piece
        # keeps its item, and the next change, renumbering the pieces at the end, finds them
        lo, end = st.bounds()

        def pieces(*bounds):
            bounds = [lo, *bounds, end]
            return list(zip(bounds, bounds[1:]))
        for new in (pieces(1, 2, 3, 4), pieces(2, 3, 4, 5), pieces(1, 2, 3, 4, 5), st.pieces):
            tab._set_pieces(new)
            shown = [tab.store.get_item(i) for i in range(tab.store.get_n_items())]
            assert [it.piece for it in shown] == new and [it.number for it in shown] == list(range(1, len(new) + 1))
            assert tab.items == {it.piece: it for it in shown}, (new, sorted(tab.items))
    finally:
        p.set_tab("edit")  # (the tab is kept from clip to clip: the next one shown would search for its cuts)
        win.remove_clip(c)
    yield from wait(lambda: not ffmpeg_on(cuts), 10, "ffmpeg reading cuts.mp4 to stop")


def tab_buttons_no_preview():
    """ Split Video and Stabilize Video, in the Edit tab's side panel, open their tabs; their page goes, and
    the focus with it, but not to a trim time, whose frames would show over the picture until it was taken
    away. The focus is on the panel, so its keys work. """
    p = panel_for(LONG)
    fresh(p)
    p.set_tab("edit")
    for label, tab in (("Split Video", "split"), ("Stabilize Video", "stabilize")):
        btn = find_widget(p, lambda w: isinstance(w, vc.Gtk.Button) and w.get_label() == label)
        btn.grab_focus()  # (as a click, or the keyboard, gives it)
        assert btn.has_focus(), label
        btn.emit("clicked")
        yield from sleep(0.3)
        assert p.tab == tab, (label, p.tab)
        assert not p.scrub_preview.get_visible() and not p.timeline.selected, \
            (label, "the hover preview showed", p.timeline.selected)
        assert p.has_focus(), (label, p.get_root().get_focus())
        p.set_tab("edit")
        yield from sleep(0.1)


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


SCENARIOS = [latest_only, picture_panel, tab_buttons_no_preview, hover_preview, trim_zoom, split_tab, split_list_keys, gstreamer_alone, frames_alone, frames_end_moved, frames_paused_for_saving, frames_with_sound,
             on_trial, gstreamer_stuck, no_flash_when_rebuilt, opencv_download, another_clip_while_playing, scrubbing, stepping, stepping_uneven, trimmed_end, tabs_and_time, subtitles_tab, speech_tools, start_cancelled,
             stabilized, stabilized_view, follow_object]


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
            where = traceback.extract_tb(e.__traceback__)[-1]
            print("FAIL {}: {} (line {}: {})".format(scenario.__name__, e, where.lineno, where.line))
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
