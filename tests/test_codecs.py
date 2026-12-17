""" the Codec choice: each encoder's options, the hardware encoders' test encode (this machine may have no
graphics card: then each says why not), x265 output, and Don't re-encode, which saves a single unedited
video as it is (its picture and sound bit for bit) and is refused, with H.264 offered, when anything needs
encoding. Then the window: the Codec menu tests the hardware when it opens and shows what it found; videos
are saved as .mkv whatever the name says. Run under a display (xvfb-run). """
import json
import os
import shutil
import subprocess
import sys
import time
from fractions import Fraction

import vctest

vc = vctest.load()
sys.excepthook = sys.__excepthook__  # a failure's traceback on the console (the app reports them with log)
GLib = vc.GLib
logged = []
vc.log = lambda *parts: logged.append(" ".join(str(x) for x in parts))
dialogs = []  # (title, text, buttons, on_response) of each message_dialog, instead of showing it
vc.message_dialog = lambda parent, title, text, details=None, kind="error", buttons=None, on_response=None: \
    dialogs.append((title, text, buttons, on_response))
caps = vc.Caps()
caps.check(vc.Job())
assert caps.ok, caps.problems
WORK = os.path.join(vctest.WORK, "codecs")
shutil.rmtree(WORK, ignore_errors=True)
os.makedirs(WORK)
A = vctest.media("a.mp4")  # 5 s, H.264 and AAC


def probe(path):
    c = vc.Clip(path)
    c.apply_probe(vc.probe_file(caps, c.path, vc.Job()))
    return c


def streams(path):
    info = json.loads(subprocess.check_output([caps.ffprobe, "-v", "error", "-print_format", "json",
                                               "-show_streams", path]))
    return info["streams"]


def length(path):
    return float(subprocess.check_output([caps.ffprobe, "-v", "error", "-show_entries", "format=duration",
                                          "-of", "csv=p=0", path]).decode())


def video_hash(path):
    """ the video's packets, hashed: the same when it was copied as it is """
    return subprocess.check_output([caps.ffmpeg, "-v", "error", "-i", path, "-map", "0:v", "-c", "copy",
                                    "-f", "streamhash", "-hash", "md5", "-"]).decode().strip()


def opt(cmd, name):
    """ the value after an option in an ffmpeg command """
    return cmd[cmd.index(name) + 1]


# ----- each encoder's options: about x264's quality at the CRF chosen, on its own scale

s = vc.RenderSettings(1920, 1080, Fraction(30), crf=20)
assert vc.encoder_args("libx264", s) == ["-c:v", "libx264", "-preset", "medium", "-crf", "20"]
assert opt(vc.encoder_args("libx265", s), "-crf") == "24"
assert opt(vc.encoder_args("h264_nvenc", s), "-cq") == "23" and opt(vc.encoder_args("hevc_nvenc", s), "-cq") == "25"
assert opt(vc.encoder_args("h264_qsv", s), "-global_quality") == "23"
assert opt(vc.encoder_args("hevc_vaapi", s), "-qp") == "25"
assert "-qp_b" in vc.encoder_args("h264_amf", s) and "-qp_b" not in vc.encoder_args("hevc_amf", s)
assert int(opt(vc.encoder_args("h264_videotoolbox", s), "-b:v")) > int(opt(vc.encoder_args("hevc_videotoolbox", s),
                                                                         "-b:v")) > 1000000
assert opt(vc.encoder_args("libx265", vc.RenderSettings(64, 64, Fraction(30), crf=50)), "-crf") == "51"  # (at most)

# which encoder makes the video: the one chosen; HDR's own when HDR is kept
assert vc.video_encoder(caps, s) == "libx264"
s.codec = "hevc_nvenc"
assert vc.video_encoder(caps, s) == "hevc_nvenc"
assert opt(vc.codec_args(caps, s)[0], "-c:v") == "hevc_nvenc"
s.hdr = {'encoder': "libx265"}
assert vc.video_encoder(caps, s) == "libx265"

# VA-API takes the frames on the graphics card: its device is opened first, and they are uploaded last
a = probe(A)
s = vc.RenderSettings(320, 180, Fraction(30), crf=30, codec="h264_vaapi")
os.environ["VIDCOMBINE_VAAPI_DEVICE"] = "/dev/dri/renderD129"
spec = vc.part_spec(caps, a, s, WORK)
cmd = spec['cmd']
assert opt(cmd, "-vaapi_device") == "/dev/dri/renderD129" and cmd.index("-vaapi_device") < cmd.index("-i"), cmd
assert opt(cmd, "-filter_complex").split("[v]")[0].endswith("format=nv12,hwupload"), opt(cmd, "-filter_complex")
assert opt(cmd, "-c:v") == "h264_vaapi"
del os.environ["VIDCOMBINE_VAAPI_DEVICE"]
# a preview is always x264, whatever is chosen
assert opt(vc.part_spec(caps, a, s, WORK, preview=True)['cmd'], "-c:v") == "libx264"

# ----- the hardware test: why it failed, in a few words

assert vc.hw_failure("[h264_nvenc @ 0x1] Cannot load libcuda.so.1\n[vost#0:0/h264_nvenc @ 0x2] Error while opening "
                     "encoder - maybe incorrect parameters\nError while filtering: Operation not permitted\n") \
    == "no NVIDIA driver (Cannot load libcuda.so.1)"
assert vc.hw_failure("[h264_qsv @ 0x1] Error creating a MFX session: -9.\n").startswith("no Quick Sync graphics")
assert vc.hw_failure("[x @ 0x1] Something new went wrong.\nConversion failed!\n") == "Something new went wrong"
assert vc.hw_failure("") == "the test encode failed"
# the software encoders pass the same test (so the test itself is sound); each hardware one passes or says why
assert caps.test_encoder("libx264", vc.Job()) is None
if "libx265" in caps.encoders:
    assert caps.test_encoder("libx265", vc.Job()) is None
for enc in caps.hw_encoders():
    why = caps.test_encoder(enc, vc.Job())
    print("  {}: {}".format(enc, why or "works"))
    assert why is None or (why and "\n" not in why), why
os.environ["VIDCOMBINE_VAAPI_DEVICE"] = ""
if not vc.vaapi_device() and "h264_vaapi" in caps.encoders:
    assert caps.test_encoder("h264_vaapi", vc.Job()) == "no VA-API device (/dev/dri/renderD*)"

# ----- x265: an HEVC video

if "libx265" in caps.encoders:
    b = probe(vctest.media("b_noaudio.mov"))
    s = vc.RenderSettings(320, 180, Fraction(30), crf=30, preset="ultrafast", codec="libx265")
    parts = [vc.part_spec(caps, c, s, WORK) for c in (a, b)]
    for p in parts:
        vc.Job().run_progress(p["cmd"], p["duration"], lambda f: None)
    lst = os.path.join(WORK, "join.txt")
    vc.write_concat_list(lst, [p["out"] for p in parts])
    out = os.path.join(WORK, "x265.mkv")
    vc.Job().run_progress(vc.join_command(caps, s, lst, out), 10, lambda f: None)
    v = [st for st in streams(out) if st["codec_type"] == "video"][0]
    assert v["codec_name"] == "hevc", v
    assert abs(length(out) - (a.duration + b.duration)) < 0.1, length(out)
    print("ok x265")

# ----- Don't re-encode: a single video as it is

assert vc.copy_problem([a]) is None
assert "joining 2 clips" in vc.copy_problem([a, probe(vctest.media("b_noaudio.mov"))])
assert "picture" in vc.copy_problem([probe(vctest.media("pic.jpg"))])
assert vc.copy_problem([]) == "there is no video yet"
for change, words in ((lambda c: setattr(c, "trim_in", 1.0), "trimmed"), (lambda c: setattr(c, "trim_out", 4.0), "trimmed"),
                      (lambda c: setattr(c, "crop", (0, 0, 100, 100)), "cropped"),
                      (lambda c: setattr(c, "rotate", 90), "turned"), (lambda c: setattr(c, "hflip", True), "mirrored"),
                      (lambda c: c.stab.update(enabled=True), "steadied")):
    c = probe(A)
    change(c)
    assert words in (vc.copy_problem([c]) or ""), (words, vc.copy_problem([c]))
hdr = probe(vctest.media("hdr_pq.mkv"))
assert vc.copy_problem([hdr]) is None and "HDR" in vc.copy_problem([hdr], keep_hdr=False)
# (a clip still being read doesn't count)
reading = vc.Clip(A)
assert vc.copy_problem([a, reading]) is None


def copy_to(clip, mute=False, subs=()):
    s = vc.RenderSettings(320, 180, Fraction(30), mute_all=mute, codec=vc.COPY_CODEC)
    out = os.path.join(WORK, "copy-{}.mkv".format(len(os.listdir(WORK))))
    vc.Job().run_progress(vc.copy_command(caps, s, clip, out, subs), clip.duration, lambda f: None)
    return out


def sound_hash(path):
    return subprocess.check_output([caps.ffmpeg, "-v", "error", "-i", path, "-map", "0:a", "-c", "copy",
                                    "-f", "streamhash", "-hash", "md5", "-"]).decode().strip()


source = video_hash(A)
out = copy_to(a)
assert video_hash(out) == source and sound_hash(out) == sound_hash(A)
assert [st["codec_name"] for st in streams(out)] == ["h264", "aac"], streams(out)
assert abs(length(out) - a.duration) < 0.05, length(out)
# muted: no sound; with subtitles: a track of them, the default if marked so
en = os.path.join(WORK, "a.en.srt")
with open(en, "w") as f:
    f.write("1\n00:00:01,000 --> 00:00:02,000\nHello\n\n")
out = copy_to(a, mute=True, subs=[(en, "eng", "", True)])
got = streams(out)
assert [st["codec_type"] for st in got] == ["video", "subtitle"] and video_hash(out) == source
assert got[1]["disposition"]["default"] == 1 and got[1]["tags"]["language"] == "eng", got[1]
muted = probe(A)
muted.muted = True
assert [st["codec_type"] for st in streams(copy_to(muted))] == ["video"]
# any sound is kept as it is (Matroska holds any), and HDR with it
pcm = os.path.join(WORK, "pcm.mkv")
subprocess.check_call([caps.ffmpeg, "-v", "error", "-i", A, "-c:v", "copy", "-c:a", "pcm_s16le", pcm])
p = probe(pcm)
assert p.acodec == "pcm_s16le"
assert [st["codec_name"] for st in streams(copy_to(p))] == ["h264", "pcm_s16le"]
out = copy_to(hdr)
assert streams(out)[0]["codec_name"] == "hevc" and streams(out)[0]["color_transfer"] == "smpte2084"
print("ok don't re-encode")

# ----- the name: a video is saved as .mkv whatever ending it is given
for name, want in (("trip.mkv", "trip.mkv"), ("trip.MKV", "trip.MKV"), ("trip", "trip.mkv"), ("trip.mp4", "trip.mkv"),
                   ("trip.webm", "trip.mkv"), ("Trip.2024", "Trip.2024.mkv"), ("a.b.mov", "a.b.mkv")):
    assert vc.mkv_name(name) == want, (name, vc.mkv_name(name), want)


# ----- the window: the Codec menu tests the hardware as it opens

app = vc.App([A], [])
failures = []


def wait(cond, secs, what):
    end = time.monotonic() + secs
    while not cond():
        if time.monotonic() > end:
            raise AssertionError("timed out after {} s waiting for {}".format(secs, what))
        yield


def rows(win):
    """ the Codec menu's rows: {name: (sensitive, why not, or "")}; and the menu's other buttons' labels """
    found, buttons = {}, []
    box = win.codec_pop.get_child()
    child = box.get_first_child()
    while child is not None:
        if isinstance(child, vc.Gtk.Box):
            b = child.get_first_child()
            name = b.get_child().get_last_child().get_text()
            last = child.get_last_child()
            found[name] = (b.get_sensitive(), last.get_text() if isinstance(last, vc.Gtk.Label) else "")
        elif isinstance(child, vc.Gtk.Button):
            buttons.append(child.get_label())
        child = child.get_next_sibling()
    rows.buttons = buttons
    return found


def window():
    win = app.window
    yield from wait(lambda: win.caps.checked and win.clips and win.clips[0].state == 'ok', 30, "the clip to be read")
    win.out_dir, win.dir_auto = WORK, False
    win.name_entry.set_text("window.mkv")
    assert win.codec_btn.get_label() == "H.264 (x264)" and win.codec_note.get_text() == ""
    hw = win.caps.hw_encoders()
    # opening the menu starts the test; the rows say so, then what was found
    win.codec_btn.popup()
    yield from wait(lambda: win.codec_pop.get_visible(), 3, "the menu to open")
    if hw:
        assert win.hw_job is not None and rows(win)[vc.VIDEO_CODECS[hw[0]][0]] == (False, "testing…"), rows(win)
    yield from wait(lambda: win.hw_job is None, 60, "the hardware tests")
    found = rows(win)
    # what can be chosen says nothing more (its tooltip does); what can't says why; no other buttons
    assert found["H.264 (x264)"] == (True, "") and found["Don't re-encode"] == (True, ""), found
    assert rows.buttons == [], rows.buttons
    for enc in hw:
        works = win.caps.hw[enc] is True
        assert found[vc.VIDEO_CODECS[enc][0]][0] == works, (enc, found)
        assert works or found[vc.VIDEO_CODECS[enc][0]][1] == win.caps.hw[enc].split(" (")[0], found
    # a hardware encoder that works can be chosen (pretend one does)
    if hw:
        win.caps.hw[hw[0]] = True
        win._update_codec_ui()
        assert rows(win)[vc.VIDEO_CODECS[hw[0]][0]] == (True, ""), rows(win)
        win._pick_codec(hw[0])
        assert win.codec_btn.get_label() == vc.VIDEO_CODECS[hw[0]][0] and "graphics card" in win.codec_note.get_text()
        assert win.collect_settings()[0].codec == hw[0]
        # (and one that doesn't is refused at the start, not halfway)
        win.caps.hw[hw[0]] = "no such card"
        win.start_render(False)
        assert win.render_job is None and dialogs[-1][0] == "Can't use this codec" and "no such card" in dialogs[-1][1]
    # an export with x264, then Don't re-encode: the next x264 export reuses the clip's part (a copy needs none,
    # and leaves it); the name's .mp4 is made .mkv
    win._pick_codec(vc.DEFAULT_CODEC)
    win.name_entry.set_text("window.mp4")
    win.start_render(False)
    yield from wait(lambda: win.render_job is None, 60, "the x264 export")
    out = os.path.join(WORK, "window.mkv")
    assert win.result_path == out and not os.path.exists(os.path.join(WORK, "window.mp4")), win.result_path
    win.name_entry.set_text("window.mkv")
    # Don't re-encode: the picture as it is, quickly; Quality has no say
    win.codec_btn.popup()
    yield from wait(lambda: win.codec_pop.get_visible(), 3, "the menu to open")
    win._pick_codec(vc.COPY_CODEC)
    assert not win.codec_pop.get_visible() and win.codec_btn.get_label() == "Don't re-encode"
    assert not win.crf_spin.get_sensitive() and "as it is" in win.codec_note.get_text()
    win.start_render(False)
    yield from wait(lambda: win.render_job is None, 30, "the copy")
    assert win.result_path == out and video_hash(out) == source, (win.result_path, out, streams(out))
    assert win.rows[win.clips[0].id].render_status == "✓ copied as it is"
    win._pick_codec(vc.DEFAULT_CODEC)
    win.start_render(False)
    yield from wait(lambda: win.render_job is None, 60, "the x264 export again")
    assert win.rows[win.clips[0].id].render_status == "✓ unchanged since the last run", \
        win.rows[win.clips[0].id].render_status
    win._pick_codec(vc.COPY_CODEC)
    # a trim needs encoding: the export offers H.264 instead
    c = win.clips[0]
    c.trim_in = 1.0
    c.emit(vc.ClipEvent.EDIT)
    yield from wait(lambda: "trimmed" in win.codec_note.get_text(), 3, "the note to say why not")
    n = len(dialogs)
    win.start_render(False)
    title, text, buttons, respond = dialogs[n]
    assert title == "Can't save without re-encoding" and "trimmed" in text and win.render_job is None, dialogs[n]
    respond("go")
    assert win.codec == vc.DEFAULT_CODEC and win.render_job is not None
    yield from wait(lambda: win.render_job is None, 60, "the export")
    got = streams(out)
    assert got[0]["codec_name"] == "h264" and abs(length(out) - 4.0) < 0.1, (got, length(out))
    # x265, by the menu
    if "libx265" in caps.encoders:
        win._pick_codec("libx265")
        win.start_render(False)
        yield from wait(lambda: win.render_job is None, 60, "the x265 export")
        assert streams(out)[0]["codec_name"] == "hevc", streams(out)
    c.trim_in = 0.0
    # the split tab's pieces can't be cut as they are either
    win._pick_codec(vc.COPY_CODEC)
    st = vc.SplitState(win, c)
    st.pieces = [(0.0, 2.0), (2.0, c.duration)]
    st.kept = lambda: st.pieces
    n = len(dialogs)
    st.start_export()
    assert dialogs[n][0] == "Can't save without re-encoding" and "pieces" in dialogs[n][1], dialogs[n]


def driver():
    try:
        yield from window()
        print("ok window")
    except AssertionError as e:
        failures.append("window")
        print("FAIL window: {}".format(e))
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
    sys.exit("codecs: FAILED " + ", ".join(failures))
print("codecs: OK")
