""" the combine pipeline end to end: probing, per-clip parts (crop, trim, turn, stabilization, muting,
odd names), joining, part reuse, and A/V sync. Run under a display (xvfb-run). """
import json
import os
import shutil
import subprocess
import time

import vctest

vc = vctest.load()
MESSAGES = []
vc.log = lambda *parts: MESSAGES.append(" ".join(str(x) for x in parts))  # the app's console messages
caps = vc.Caps()
caps.check(vc.Job())
assert caps.ok, caps.problems
WORK = os.path.join(vctest.WORK, "pipeline")
shutil.rmtree(WORK, ignore_errors=True)
os.makedirs(WORK)

# time formatting rounds before splitting into minutes and hours
assert vc.fmt_time(59.996) == "1:00.00", vc.fmt_time(59.996)
assert vc.fmt_time(3599.999) == "1:00:00.00", vc.fmt_time(3599.999)
assert vc.fmt_time(65.4, False) == "1:05"

# output names work unquoted on a command line
assert vc.safe_stem("it's [a]:b,c;d") == "it_s_a_b_c_d", vc.safe_stem("it's [a]:b,c;d")
assert vc.safe_stem("-rf .hidden") .startswith(tuple("abcdefghijklmnopqrstuvwxyz")), vc.safe_stem("-rf .hidden")
assert vc.safe_stem("Café über") == "Cafe_uber", vc.safe_stem("Café über")

# hidden files in folders are skipped (e.g. a .partial left by an interrupted save)
d = os.path.join(WORK, "dirtest")
os.makedirs(d)
open(os.path.join(d, ".x.partial-1.mkv"), "w").close()
shutil.copy(vctest.media("a.mp4"), os.path.join(d, "clip.mp4"))
assert vc.expand_paths([d]) == [os.path.join(d, "clip.mp4")]

# a relative name starting with "-" isn't taken for an ffmpeg option
shutil.copy(vctest.media("a.mp4"), os.path.join(d, "-x.mp4"))
cwd = os.getcwd()
os.chdir(d)
c = vc.Clip("-x.mp4")
c.apply_probe(vc.probe_file(caps, c.path, vc.Job()))
assert (c.width, c.height) == (1280, 720)
os.chdir(cwd)

# a damaged file is reported, not crashed on
try:
    vc.probe_file(caps, vctest.media("corrupt.mp4"), vc.Job())
    raise AssertionError("corrupt.mp4 was accepted")
except vc.UserError as e:
    print("corrupt.mp4:", e)


def probe(name):
    c = vc.Clip(vctest.media(name))
    c.apply_probe(vc.probe_file(caps, c.path, vc.Job()))
    return c


a = probe("a.mp4"); a.crop = (100, 50, 801, 451); a.trim_in, a.trim_out = 1.0, 3.5
b = probe("b_noaudio.mov"); b.trim_out = 2.0
rot = probe("rot.mp4")
assert (rot.vw, rot.vh) == (720, 1280), "the display rotation wasn't applied: {}x{}".format(rot.vw, rot.vh)
pic = probe("pic.jpg"); pic.image_duration = 1.5
sh = probe("shaky.mp4"); sh.stab["enabled"] = True; sh.trim_in, sh.trim_out = 1.0, 4.0
lb = probe("letterbox.mp4"); lb.muted = True
ana = probe("anamorphic.mkv")
uhd = probe("uhd.mkv"); uhd.rotate = 90; uhd.hflip = True  # turned and mirrored in the editor
weird = probe("it's [a]:b,c;d.mp4"); weird.trim_out = 1.5
order = [a, b, rot, pic, sh, lb, ana, uhd, weird]
if not caps.stab_method:
    print("this ffmpeg has no stabilization filter; the shaky clip is left as it is")
    sh.stab["enabled"] = False
expected = sum(c.effective_duration for c in order)

# the parts folder has a quote in its path, to test the concat list's quoting
parts_dir = os.path.join(WORK, "parts it's [q]")
os.makedirs(parts_dir)
out_dir = os.path.join(WORK, "out")
os.makedirs(out_dir)


def render(s, out, preview=False):
    parts = [vc.part_spec(caps, c, s, parts_dir, preview) for c in order]
    t0 = time.time()
    encoded = 0
    for p in parts:
        if os.path.exists(p["out"]):
            continue
        if p["analysis"] and not os.path.exists(p["analysis"]["trf"]):
            vc.run_stab_analysis(caps, p["analysis"], vc.Job(), lambda f: None)
            n = sum(1 for line in open(p["analysis"]["trf"]) if line.startswith("Frame"))
            assert 80 <= n <= 100, "the analysis should cover just the kept 3 s (~90 frames), not {}".format(n)
        cmd = p["cmd"][:-1] + [p["out"] + ".tmp.mkv"]
        vc.Job().run_progress(cmd, p["duration"], lambda f: None)
        os.replace(p["out"] + ".tmp.mkv", p["out"])
        encoded += 1
    lst = os.path.join(parts_dir, "join.txt")
    vc.write_concat_list(lst, [p["out"] for p in parts])
    vc.Job().run_progress(vc.join_command(caps, s, lst, out, preview), expected, lambda f: None)
    info = json.loads(subprocess.check_output(["ffprobe", "-v", "error", "-print_format", "json",
                                               "-show_streams", "-show_format", out]))
    print("{}: encoded {}/{} parts in {:.1f} s; streams {}; length {:.2f} s (expected {:.2f})".format(
        os.path.basename(out), encoded, len(parts), time.time() - t0,
        [(st["codec_type"], st.get("codec_name"), st.get("width"), st.get("height")) for st in info["streams"]],
        float(info["format"]["duration"]), expected))
    assert abs(float(info["format"]["duration"]) - expected) < 0.3
    return info, encoded


w, h, fps = vc.default_settings(order)
render(vc.RenderSettings(w, h, fps, ext=".mkv"), os.path.join(out_dir, "parts.mkv"))
# A/V sync: audio and video stream lengths in an mp4 (mkv streams don't carry durations)
info, _ = render(vc.RenderSettings(w, h, fps, ext=".mp4"), os.path.join(out_dir, "parts.mp4"))
v = [float(x["duration"]) for x in info["streams"] if x["codec_type"] == "video"][0]
au = [float(x["duration"]) for x in info["streams"] if x["codec_type"] == "audio"][0]
print("  mp4 video {:.3f} s, audio {:.3f} s (difference {:.0f} ms)".format(v, au, abs(v - au) * 1000))
assert abs(v - au) < 0.1
# change one clip: only its part is encoded again
lb.muted = False
_, n = render(vc.RenderSettings(w, h, fps, ext=".mp4"), os.path.join(out_dir, "parts2.mp4"))
assert n == 1, n
info, _ = render(vc.RenderSettings(w, h, fps, mute_all=True, ext=".mkv"), os.path.join(out_dir, "muted.mkv"))
assert all(x["codec_type"] == "video" for x in info["streams"]), "muting the output left a sound track"
render(vc.RenderSettings(w, h, fps, ext=".mp4"), os.path.join(out_dir, "preview.mp4"), preview=True)
if "libvpx-vp9" in caps.encoders and "libopus" in caps.encoders:
    render(vc.RenderSettings(640, 360, fps, crf=30, ext=".webm"), os.path.join(out_dir, "small.webm"))

vc.remove_session_dir()
shutil.rmtree(WORK)
print("pipeline: OK")
