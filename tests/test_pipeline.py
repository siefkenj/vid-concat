""" the combine pipeline end to end: probing, per-clip parts (crop, trim, turn, stabilization, muting,
odd names), joining, part reuse, and A/V sync. Run under a display (xvfb-run). """
import itertools
import json
import math
import os
import random
import shutil
import subprocess
import sys
import time
from fractions import Fraction

import vctest

vc = vctest.load()
MESSAGES = []
sys.excepthook = sys.__excepthook__  # a failure's traceback on the console (the app reports them with log)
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

# suggested output names: plain ASCII, spaces kept (collapsed to one), never a leading "-" or "."
assert vc.safe_stem("it's [a]:b,c;d") == "it_s a_b_c_d", vc.safe_stem("it's [a]:b,c;d")
assert vc.safe_stem("-rf .hidden") .startswith(tuple("abcdefghijklmnopqrstuvwxyz")), vc.safe_stem("-rf .hidden")
assert vc.safe_stem("Café über") == "Cafe uber", vc.safe_stem("Café über")
assert vc.safe_stem("  My  holiday\tvideo (2024) ") == "My holiday video (2024)", vc.safe_stem("  My  holiday\tvideo (2024) ")
assert vc.safe_stem("(Final) cut") == "(Final) cut" and vc.safe_stem("Trip [2]") == "Trip 2"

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

# Auto-Crop finds bars of any one colour, and none where the picture fills the frame
assert vc.detect_crop(caps, lb, vc.Job()) == (0, 92, 1280, 536), vc.detect_crop(caps, lb, vc.Job())
assert vc.detect_crop(caps, a, vc.Job()) in (None, (0, 0, 1280, 720)), vc.detect_crop(caps, a, vc.Job())
row = bytes([200, 0, 0]) * 2 + bytes([9, 99, 199]) * 6 + bytes([200, 0, 0]) * 2  # 10 px: red bars, blue
assert vc.find_borders(row * 6, 10, 6) == (2, 2, 0, 0), vc.find_borders(row * 6, 10, 6)
frame = bytes([255, 255, 255]) * 10 + row * 4 + bytes([255, 255, 255]) * 10  # and white rows above and below
assert vc.find_borders(frame, 10, 6)[2:] == (1, 1), vc.find_borders(frame, 10, 6)
assert vc.find_borders(bytes(10 * 6 * 3), 10, 6) is None  # all black: a fade, not bars

# turning by any angle: the editor's (angle, mirrors) and the stored (rotate, hflip) agree both ways, and
# the box around the turned picture is the size ffmpeg makes it
for angle in (0, 10, -10, 90, 92.5, 180, -135):
    for h in (False, True):
        for v in (False, True):
            t = vc.Clip("/x")
            t.rotate, t.hflip = vc.Clip.stored_turn(angle, h, v)
            t.mirror_v = v
            got = t.view_turn
            assert abs((got[0] - angle + 180) % 360 - 180) < 1e-6 and got[1:] == (h, v), (angle, h, v, got)
tilted = probe("a.mp4"); tilted.rotate = 357.5
out = subprocess.run([caps.ffmpeg, "-hide_banner", "-i", tilted.path, "-frames:v", "1", "-vf",
                      vc.orient_filter(tilted.orient) + ",showinfo", "-f", "null", "-"],
                     capture_output=True, text=True).stderr
assert " s:{}x{} ".format(tilted.vw, tilted.vh) in out, ((tilted.vw, tilted.vh), out[-600:])
x, y, w, h = vc.straight_crop(1280, 720, 357.5)
assert (w, h) == (1186, 666) and x + w <= tilted.vw and y + h <= tilted.vh, (x, y, w, h)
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
        if p["moves"]:
            vc.write_stab_moves(caps, p["moves"], vc.Job())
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
def stream_end(path, kind):
    """ where a stream's last packet ends (Matroska records no length for each stream) """
    out = subprocess.check_output(["ffprobe", "-v", "error", "-select_streams", kind, "-show_entries",
                                   "packet=pts_time,duration_time", "-of", "csv=p=0", path]).decode()
    return max(float(a) + float(b or 0) for a, b in (line.split(",")[:2] for line in out.split() if line))


render(vc.RenderSettings(w, h, fps), os.path.join(out_dir, "parts.mkv"))
# A/V sync: the audio and video streams end together
v, au = stream_end(os.path.join(out_dir, "parts.mkv"), "v"), stream_end(os.path.join(out_dir, "parts.mkv"), "a")
print("  video {:.3f} s, audio {:.3f} s (difference {:.0f} ms)".format(v, au, abs(v - au) * 1000))
assert abs(v - au) < 0.1
# change one clip: only its part is encoded again
lb.muted = False
_, n = render(vc.RenderSettings(w, h, fps), os.path.join(out_dir, "parts2.mkv"))
assert n == 1, n
info, _ = render(vc.RenderSettings(w, h, fps, mute_all=True), os.path.join(out_dir, "muted.mkv"))
assert all(x["codec_type"] == "video" for x in info["streams"]), "muting the output left a sound track"
render(vc.RenderSettings(w, h, fps), os.path.join(out_dir, "preview.mp4"), preview=True)


# vid.stab: the saved video is made with the moves the stabilized view draws (stab_path), and those are the
# moves vid.stab's own smoothing makes; with black edges, the edge is clean (not vid.stab's 10 px blur)
if caps.stab_method == "vidstab":
    def gray_frames(vf, n=None):
        cmd = (["ffmpeg", "-v", "error"] + vc.seek_args(*vc.clip_range(sh)) + ["-i", sh.path, "-vf",
               "setpts=PTS-STARTPTS," + vf + ",format=gray"] + (["-frames:v", str(n)] if n else [])
               + ["-f", "rawvideo", "-"])
        raw = subprocess.run(cmd, capture_output=True, check=True).stdout
        size = sh.width * sh.height
        return [raw[i * size:(i + 1) * size] for i in range(len(raw) // size)]

    spec = vc.stab_analysis_spec(sh)
    W, H = sh.width, sh.height
    for zoom_mode, zoom in (("none", 0), ("auto", 0), ("none", 5)):
        st = dict(sh.stab, smoothing=20, zoom_mode=zoom_mode, zoom=zoom, edges="keep")
        moves = {'trf': spec['trf'], 'stab': st, 'width': W, 'height': H,
                 'file': os.path.join(WORK, "{}-{}.moves".format(zoom_mode, zoom))}
        vc.write_stab_moves(caps, moves, vc.Job())
        ours = gray_frames(vc.stab_filter("vidstab", st, moves['file']))
        theirs = gray_frames("vidstabtransform=input={}:smoothing=20:optzoom={}:zoom={}:crop=keep:interpol=bicubic"
                             .format(vc.ff_quote(spec['trf']), {"none": 0, "auto": 1}[zoom_mode], zoom))
        assert len(ours) == len(theirs) > 80, (len(ours), len(theirs))
        inner = [y * W + x for y in range(H // 5, H * 4 // 5, 3) for x in range(W // 5, W * 4 // 5, 3)]
        worst = max(sum(abs(a[i] - b[i]) for i in inner) / len(inner) for a, b in zip(ours, theirs))
        print("vid.stab with our moves ({} zoom {}): within {:.2f} grey levels of its own".format(zoom_mode, zoom,
                                                                                                   worst))
        assert worst < 0.5, (zoom_mode, zoom, worst)
    # a frame moved 40 px right: black up to the picture, which starts at once (vid.stab alone fades it in)
    still = os.path.join(WORK, "right40.moves")
    with open(still, "w") as f:
        f.writelines("{} 40 0 0 0 0\n".format(i) for i in range(200))
    plain = gray_frames("null", 3)[2]
    moved = gray_frames(vc.stab_filter("vidstab", dict(sh.stab, edges="black"), still), 3)[2]
    for y in range(10, H - 10, H // 7):
        r, src = moved[y * W:(y + 1) * W], plain[y * W:(y + 1) * W]
        assert max(r[:40]) <= 16, ("not black left of the picture", y, list(r[30:42]))
        assert all(abs(r[x] - src[x - 40]) <= 2 for x in range(40, 60)), ("the picture's edge isn't kept", y)
    unpadded = gray_frames("vidstabtransform=input={}:relative=0:smoothing=0:crop=black".format(vc.ff_quote(still)),
                           3)[2]
    assert any(unpadded[y * W + 35] > 16 for y in range(10, H - 10, H // 7)), "vid.stab no longer blurs the edge?"

    # a piece of a stabilized clip (Export Separate Clips) is stabilized as the whole is: the same analysis,
    # and the whole's moves from the piece's first frame on (not smoothed and zoomed on its own)
    piece = sh.snapshot()
    piece.trim_in = 2.0
    s30 = vc.RenderSettings(640, 360, Fraction(30))
    whole_p, piece_p = vc.part_spec(caps, sh, s30, parts_dir), vc.part_spec(caps, piece, s30, parts_dir, whole=sh)
    assert piece_p["analysis"]["key"] == whole_p["analysis"]["key"] and piece_p["moves"]["first"] == 30, \
        (piece_p["analysis"]["key"], piece_p["moves"]["first"])
    read_moves = lambda m: [line.split()[1:] for line in open(vc.write_stab_moves(caps, m, vc.Job()))
                            if not line.startswith("#")]
    whole_m, piece_m = read_moves(whole_p["moves"]), read_moves(piece_p["moves"])
    assert piece_m == whole_m[30:] and len(piece_m) > 50, (len(piece_m), len(whole_m))

# the camera path's smoothing (smooth_path) is vid.stab's gaussian: exactly at small smoothings, and within a
# small fraction of a pixel of it at large ones, where it is worked out exactly only every few frames
def exact_smooth(cols, mu):
    n, sig2 = len(cols[0]), (mu / 2.0) ** 2
    ker = [math.exp(-((k - mu) ** 2) / sig2) for k in range(2 * mu + 1)]
    out = [[0.0] * n for _ in cols]
    for i in range(n):
        lo, hi = max(0, i - mu), min(n, i + mu + 1)
        kk = ker[lo - i + mu:hi - i + mu]
        for col, o in zip(cols, out):
            o[i] = sum(map(float.__mul__, kk, col[lo:hi])) / sum(kk)
    return out


rng = random.Random(3)  # shake of a few px a frame, a jolt now and then
shake = [(rng.gauss(0, 3) + (40 if i % 997 == 0 else 0), rng.gauss(0, 3), rng.gauss(0, 0.002)) for i in range(4000)]
path = [list(itertools.accumulate(m[k] for m in shake)) for k in range(3)]
for mu in (20, 170, 400):
    err = max(abs(x - y) for ca, cb in zip(vc.smooth_path(path, mu), exact_smooth(path, mu)) for x, y in zip(ca, cb))
    print("  smoothing {}: within {:.4f} px of vid.stab's".format(mu, err))
    assert err < (1e-9 if mu < 32 else 0.05), (mu, err)
assert all(abs(x - y) < 1e-3 for x, y in zip(vc.smooth_path([[1.0, 2.0]], 50)[0],  # shorter than the window
                                            exact_smooth([[1.0, 2.0]], 50)[0]))

# HDR: kept when every clip is the same kind of HDR, otherwise all made SDR; pictures are always SDR
def video_color(path):
    st = json.loads(subprocess.check_output(["ffprobe", "-v", "error", "-select_streams", "v:0", "-print_format",
                                             "json", "-show_streams", path]))["streams"][0]
    return st["pix_fmt"], st.get("color_transfer"), st.get("color_primaries")


pq, pq2, hlg = probe("hdr_pq.mkv"), probe("hdr_pq.mkv"), probe("hdr_hlg.mkv")
pq2.trim_in = 0.5
assert (pq.hdr, hlg.hdr, a.hdr, pic.hdr) == ("PQ", "HLG", None, None), (pq.hdr, hlg.hdr, a.hdr, pic.hdr)
assert caps.can_tonemap, "this ffmpeg has no lut3d: HDR can't be tested"
assert vc.Caps().can_tonemap  # pictures wanted before ffmpeg has been asked are converted too
enc = caps.hdr_encoder()
plan = lambda clips, keep=True: vc.hdr_plan(caps, [c.color for c in clips], keep)
assert plan([a, b]) == (None, ""), plan([a, b])
for clips, keep in (([pq, a], True), ([pq, hlg], True), ([pq, pq2], False), ([pq, pic], True)):
    out, note = plan(clips, keep)
    assert out is None and "SDR" in note, (clips, keep, out, note)
    print("  HDR:", note)
if enc:
    out, note = plan([pq, pq2])
    assert out and out["transfer"] == "smpte2084" and out["encoder"] == enc, out
    assert out["cll"] == (1000, 300) or pq.color["cll"] is None, out  # the light level, if ffprobe shows it
    print("  HDR:", note)

# pictures from an HDR video are made SDR (not its PQ code values shown as they are)
raw = vc.extract_rgb(caps, pq.path, pq.video_index, 1.0, 64, 36, vc.Job())
sdr = vc.extract_rgb(caps, pq.path, pq.video_index, 1.0, 64, 36, vc.Job(), color=pq.color)
assert len(sdr) == len(raw) == 64 * 36 * 3 and sdr != raw
# the same as ffmpeg's own (optional) zscale + tonemap does it, when this ffmpeg has those
if {"zscale", "tonemap"} <= caps.filters:
    ref = subprocess.check_output([caps.ffmpeg, "-v", "error", "-ss", "1", "-i", pq.path, "-frames:v", "1", "-vf",
                                   "scale=64:36:flags=area,zscale=tin=smpte2084:min=bt2020nc:pin=bt2020:rin=limited:"
                                   "t=linear:npl=100,format=gbrpf32le,zscale=p=bt709,tonemap=tonemap=mobius:desat=0:"
                                   "peak=10,zscale=t=bt709:m=bt709:r=full,format=gbrp", "-f", "rawvideo",
                                   "-pix_fmt", "rgb24", "-"])
    diff = sum(abs(x - y) for x, y in zip(ref, sdr)) / len(sdr)
    print("  HDR pictures: {:.2f} levels from zscale's on average".format(diff))
    # the test picture's colours are brighter and more saturated than any real HDR video, where the two
    # differ most (on real footage they are 1-2 levels apart)
    assert diff < 10, diff

order = [pq, pq2]
expected = sum(c.effective_duration for c in order)
s = vc.RenderSettings(640, 360, Fraction(30))
if enc:
    s.hdr = plan(order)[0]
    render(s, os.path.join(out_dir, "hdr.mkv"))
    assert video_color(os.path.join(out_dir, "hdr.mkv")) == ("yuv420p10le", "smpte2084", "bt2020"), \
        video_color(os.path.join(out_dir, "hdr.mkv"))
# the preview of HDR clips is SDR
render(s, os.path.join(out_dir, "hdr-preview.mp4"), preview=True)
assert video_color(os.path.join(out_dir, "hdr-preview.mp4")) == ("yuv420p", "bt709", "bt709"), \
    video_color(os.path.join(out_dir, "hdr-preview.mp4"))
# keeping HDR turned off: SDR, though every clip is HDR
s = vc.RenderSettings(640, 360, Fraction(30))
s.hdr = plan(order, keep=False)[0]
assert s.hdr is None
render(s, os.path.join(out_dir, "hdr-off.mkv"))
assert video_color(os.path.join(out_dir, "hdr-off.mkv")) == ("yuv420p", "bt709", "bt709"), \
    video_color(os.path.join(out_dir, "hdr-off.mkv"))
# mixed HDR and SDR: all SDR (the HDR clip first, so the file's colour tags are its part's)
order = [hlg, a, pq]
expected = sum(c.effective_duration for c in order)
s = vc.RenderSettings(640, 360, Fraction(30))
s.hdr = plan(order)[0]
assert s.hdr is None
render(s, os.path.join(out_dir, "mixed.mkv"))
assert video_color(os.path.join(out_dir, "mixed.mkv")) == ("yuv420p", "bt709", "bt709"), \
    video_color(os.path.join(out_dir, "mixed.mkv"))

# splitting a clip at a frame (the Split tab, making clips): the two parts are the whole kept part, no frame
# lost or doubled
cuts = vc.Clip(vctest.media("cuts.mp4"))
cuts.apply_probe(vc.probe_file(caps, cuts.path, vc.Job()))
cuts.trim_in, cuts.trim_out = 1.0, 8.0
cuts.crop, cuts.stab["enabled"] = (40, 20, 560, 320), False
assert cuts.split_point(1.02) is None and cuts.split_point(7.99) is None  # nothing left on one side
# the cut is at the frame shown there: the first starting at or after the playhead
fps = float(cuts.fps)
assert abs(cuts.split_point(3.0) - 3.0) < 1e-9 and abs(cuts.split_point(3.0 + 0.6 / fps) - (3.0 + 1 / fps)) < 1e-9
s = vc.RenderSettings(640, 360, Fraction(30), crf=0, preset="ultrafast")


def frame_sums(c, name):
    out = os.path.join(WORK, name + ".mkv")
    p = vc.part_spec(caps, c, s, parts_dir, False)
    vc.Job().run_progress(p["cmd"][:-1] + [out], p["duration"], lambda f: None)
    md5 = subprocess.check_output(["ffmpeg", "-v", "error", "-i", out, "-map", "0:v", "-vf", "scale=32:18",
                                   "-f", "framemd5", "-"]).decode()
    return [line.rsplit(",", 1)[-1].strip() for line in md5.splitlines() if line and not line.startswith("#")]


whole = frame_sums(cuts, "whole")
for at in (3.34, 1.06, 7.92):  # each the frame shown there: the second part starts on it
    first = vc.Clip(cuts.path)
    first.apply_probe(vc.probe_file(caps, cuts.path, vc.Job()))
    first.trim_in, first.trim_out, first.crop, first.stab = 1.0, 8.0, cuts.crop, dict(cuts.stab)
    t = first.split_point(at)
    second = first.duplicate()
    second.trim_in, first.trim_out = t, t
    assert second.id != first.id and second.crop == first.crop and second.stab is not first.stab
    a, b = frame_sums(first, "first"), frame_sums(second, "second")
    print("split at {:.4f}: {} + {} frames of {}".format(t, len(a), len(b), len(whole)))
    assert a + b == whole, (t, len(a), len(b), len(whole))

vc.remove_session_dir()
shutil.rmtree(WORK)
print("pipeline: OK")
