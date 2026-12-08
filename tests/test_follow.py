""" following an object: the geometry (follow_path puts the object in the middle of the crop however the clip
is turned, and its zoom modes keep the crop inside the frame), tracking it (track_spec and run_track: from its
marks, forwards and backwards, again only from a changed mark), and the saved video (the object stays in the
middle of the output). Run under a display (xvfb-run). """
import math
import os
import shutil
import subprocess
from fractions import Fraction

import vctest

vc = vctest.load()
caps = vc.Caps()
caps.check(vc.Job())
caps.check_tracker(vc.Job())
assert caps.ok, caps.problems
WORK = os.path.join(vctest.WORK, "follow")
shutil.rmtree(WORK, ignore_errors=True)
os.makedirs(WORK)


# ----- the geometry, without tracking anything

def geometry(width, height, sar=1, rotate=0, hflip=False, crop=None):
    c = vc.Clip("/x")
    c.info = vc.FileInfo(width=width, height=height, sar=Fraction(sar))
    c.rotate, c.hflip, c.crop = rotate, hflip, crop
    return vc.follow_geometry(c)


def frame_xy(box, geo):
    """ the middle of a box (fractions of the frame), in square pixels of the frame from its middle """
    W, H = geo['width'] * geo['sar'], geo['height']
    return (box[0] + box[2] / 2 - 0.5) * W, (box[1] + box[3] / 2 - 0.5) * H


def middle_pixel(geo):
    """ where vid.stab's middle is from the frame's (square pixels): its middle pixel's middle, which an even
    size has half a pixel right of (below) the middle """
    return (geo['width'] // 2 + 0.5 - geo['width'] / 2) * geo['sar'], geo['height'] // 2 + 0.5 - geo['height'] / 2


def moved(move, x, y, geo):
    """ where vid.stab moves the point (x, y) (square pixels of the frame, from its middle) by `move`: it takes
    the picture at p (from its middle pixel, e) from z·p - t, so puts the point at p at (p + t) / z """
    tx, ty, a, zoom = move
    z = 1 - zoom / 100
    ex, ey = middle_pixel(geo)
    return ex + (x - ex + tx * geo['sar']) / z, ey + (y - ey + ty) / z


def source(move, x, y, geo):
    """ the other way: where the point shown at (x, y) is taken from """
    tx, ty, a, zoom = move
    z = 1 - zoom / 100
    ex, ey = middle_pixel(geo)
    return ex + z * (x - ex) - tx * geo['sar'], ey + z * (y - ey) - ty


# an object circling about the frame, lost now and then
boxes = [(0.45 + 0.35 * math.cos(i / 20), 0.45 + 0.3 * math.sin(i / 13), 0.1, 0.1) for i in range(300)]
boxes = [None if 100 <= i < 110 or i == 200 else b for i, b in enumerate(boxes)]
plain = dict(vc.DEFAULT_STAB, follow_smoothing=0, follow_hold=0, zoom=0)
cases = [("no crop", geometry(640, 360)),
         ("crop", geometry(640, 360, crop=(100, 40, 320, 200))),
         ("turned and mirrored", geometry(640, 360, rotate=90, hflip=True, crop=(40, 100, 200, 320))),
         ("non-square pixels", geometry(720, 480, sar=Fraction(32, 27), crop=(200, 100, 300, 250))),
         ("turned a little", geometry(640, 360, rotate=10, crop=(150, 100, 400, 220)))]
for name, geo in cases:
    W, H = geo['width'] * geo['sar'], geo['height']
    corners, middle = vc.follow_window(geo)
    target = vc.frame_to_shown(middle[0], middle[1], geo)
    if geo['crop']:
        x, y, w, h = geo['crop']
        assert max(abs(target[0] - (x + w / 2)), abs(target[1] - (y + h / 2))) < 1e-6, (name, target)
    # a box drawn on the picture as shown, and back
    for b in boxes[:3]:
        back = vc.shown_to_box(*vc.box_to_shown(b, geo), geo)
        if not geo['rotate'] % 90:
            assert max(abs(p - q) for p, q in zip(b, back)) < 1e-4, (name, b, back)
    for zoom_mode in ("none", "adaptive", "inside"):
        st = dict(plain, follow_zoom=zoom_mode)
        moves = vc.follow_path(boxes, st, geo)
        assert len(moves) == len(boxes)
        off_middle = 0.0
        for i, (move, b) in enumerate(zip(moves, boxes)):
            if b is None:
                continue
            got = vc.frame_to_shown(*moved(move, *frame_xy(b, geo), geo), geo)
            miss = math.hypot(got[0] - target[0], got[1] - target[1])
            if zoom_mode != "inside":  # always in the middle
                assert miss < 1e-6, (name, zoom_mode, i, got, target)
            off_middle = max(off_middle, miss)
            if zoom_mode != "none":  # what is kept is all picture: its corners are taken from inside the frame
                for k in corners:
                    sx, sy = source(move, k[0], k[1], geo)
                    assert abs(sx) <= W / 2 + 1e-6 and abs(sy) <= H / 2 + 1e-6, (name, zoom_mode, i, sx, sy)
        if zoom_mode == "adaptive":
            steps = max(abs(a[3] - b[3]) for a, b in zip(moves, moves[1:]))
            assert steps <= vc.FOLLOW_ZOOM_SPEED + 1e-9, (name, steps)
        if zoom_mode == "inside" and geo['crop']:  # with room to move, it follows (not just holds still)
            xs = [m[0] for m in moves]
            assert max(xs) - min(xs) > 20, (name, max(xs) - min(xs))
        print("  {}, {}: {}".format(name, zoom_mode, "in the middle" if off_middle < 1e-6 else
                                    "up to {:.0f} px from the middle".format(off_middle)))
    # lost frames: in a straight line between where it was before and after
    m = vc.follow_path(boxes, dict(plain, follow_zoom="none"), geo)
    a, b, mid = frame_xy(boxes[99], geo), frame_xy(boxes[110], geo), moved(m[105], 0, 0, geo)
    want = [o - (p + (q - p) * 6 / 11) for o, p, q in zip(middle, a, b)]  # (it goes to the crop's middle)
    assert max(abs(mid[0] - want[0]), abs(mid[1] - want[1])) < 1e-6, (name, mid, want)

# holding still: the picture doesn't move while the object stays near the middle, then follows it
geo = geometry(640, 360, crop=(160, 90, 320, 180))
wobble = [(0.45 + 0.01 * math.sin(i), 0.45, 0.1, 0.1) for i in range(50)] + \
         [(0.45 + 0.004 * i, 0.45, 0.1, 0.1) for i in range(50)]
held = vc.follow_path(wobble, dict(plain, follow_zoom="none", follow_hold=10), geo)
assert len({round(m[0], 9) for m in held[:50]}) == 1, held[:5]
assert held[-1][0] < held[50][0] - 10, (held[50], held[-1])
# smoothing: the path is smoothed as the camera's is, so a jump is spread over the frames around it
jump = [(0.3, 0.45, 0.1, 0.1)] * 50 + [(0.6, 0.45, 0.1, 0.1)] * 50
sm = vc.follow_path(jump, dict(plain, follow_zoom="none", follow_smoothing=10), geo)
steps = [abs(a[0] - b[0]) for a, b in zip(sm, sm[1:])]
assert max(steps) < 0.3 * 192 / 2 and abs(sm[0][0] - sm[-1][0]) > 150, (max(steps), sm[0], sm[-1])
assert vc.follow_path([None] * 5, plain, geo) == [(0.0, 0.0, 0.0, 0.0)] * 5
print("follow_path: OK")


# ----- tracking an object, and the video saved following it

if not caps.can_follow:
    print("can't follow an object here ({}): tracking not tested".format(caps.follow_problem()))
    vc.remove_session_dir()
    shutil.rmtree(WORK)
    raise SystemExit(0)
print("tracker:", caps.tracker)


def truth(t):
    """ where the middle of the square in moving.mp4 is at time t (see make_media.sh): ffmpeg's overlay puts
    its corner on a whole pixel, rounded down to an even one (as the colours are stored for each 2 x 2) """
    return (int(40 + 120 * t) & ~1) + 24, (int(156 + 90 * math.sin(1.5 * t)) & ~1) + 24


def mark(t):
    x, y = truth(t)
    return (t, (x - 24) / 640, (y - 24) / 360, 48 / 640, 48 / 360)


def clip(**edits):
    c = vc.Clip(vctest.media("moving.mp4"))
    c.apply_probe(vc.probe_file(caps, c.path, vc.Job()))
    c.stab.update(enabled=True, mode="follow")
    for k, v in edits.items():
        setattr(c, k, v)
    return c


def track(c):
    spec = vc.track_spec(caps, c)
    progress = []
    vc.run_analysis(caps, spec, vc.Job(), progress.append)
    assert progress and progress[-1] == 1.0, progress[-3:]
    return spec, vc.read_track(spec['trf'])


def worst_miss(boxes, start=0.0):
    worst = 0.0
    for i, b in enumerate(boxes):
        assert b is not None, ("lost at frame", i)
        x, y = truth(start + i / 30)
        worst = max(worst, math.hypot((b[0] + b[2] / 2) * 640 - x, (b[1] + b[3] / 2) * 360 - y))
    return worst


# marked at 1 s: tracked from there to the end, and back to the start
c = clip()
c.stab['track'] = (mark(1.0),)
spec, got = track(c)
assert [s['kind'] for s in spec['segments']] == ['back', 'fwd'], spec['segments']
assert len(got) == 120, len(got)
print("tracked from a mark at 1 s: within {:.1f} px".format(worst_miss(got)))
assert worst_miss(got) < 6
# marked again at 2.5 s: only from the mark before it on is tracked again; the part before 1 s is kept
c.stab['track'] = (mark(1.0), mark(2.5))
spec2 = vc.track_spec(caps, c)
have = [os.path.exists(s['out']) for s in spec2['segments']]
assert have == [True, False, False], have
spec2, got2 = track(c)
assert len(got2) == 120 and worst_miss(got2) < 6, (len(got2), worst_miss(got2))
assert got2[:30] == got[:30]  # (the same piece)
assert got2[75] == tuple(round(v, 5) for v in mark(2.5)[1:]), (got2[75], mark(2.5))
# trimmed: the track is of the kept part, frame for frame; a mark outside it is ignored
t = clip(trim_in=0.5, trim_out=3.5)
t.stab['track'] = (mark(0.2), mark(2.0))
spec3, got3 = track(t)
assert [s['t'] for s in spec3['segments']] == [2.0, 2.0], spec3['segments']
assert abs(len(got3) - 90) <= 1 and worst_miss(got3, 0.5) < 6, (len(got3), worst_miss(got3, 0.5))
# nothing marked: it says so
t.stab['track'] = (mark(3.8),)
try:
    vc.track_spec(caps, t)
    raise AssertionError("followed with no mark in the kept part")
except vc.UserError as e:
    assert "Mark the object" in str(e), e
# the tracking process fails: its message comes through
bad = dict(spec, key="bad", trf=os.path.join(WORK, "bad.track"),
           segments=[dict(spec['segments'][1], out=os.path.join(WORK, "bad.json"))], path=os.path.join(WORK, "none.mp4"))
# (what else it writes to stderr, as OpenCV may on loading, isn't taken for why)
_worker_cmd = vc.track_worker_cmd
vc.track_worker_cmd = lambda *a: ["sh", "-c", 'echo "a warning on loading" >&2; exec "$@"', "sh"] + _worker_cmd(*a)
try:
    vc.run_track(caps, bad, vc.Job(), lambda f: None)
    raise AssertionError("tracking a missing file worked")
except vc.UserError as e:
    print("a missing file:", e)
    assert "warning" not in str(e) and "couldn't be tracked" not in str(e) and "a warning" in e.details, \
        (str(e), e.details)
finally:
    vc.track_worker_cmd = _worker_cmd
assert not os.path.exists(bad['trf'])


def object_middles(path, w, h):
    """ the middle of the orange square in each frame of a video (None where it doesn't show) """
    raw = subprocess.run(["ffmpeg", "-v", "error", "-i", path, "-f", "rawvideo", "-pix_fmt", "rgb24", "-"],
                         capture_output=True, check=True).stdout
    size, out = w * h * 3, []
    for f in range(len(raw) // size):
        frame = raw[f * size:(f + 1) * size]
        xs = ys = n = 0
        for y in range(h):
            row = frame[y * w * 3:(y + 1) * w * 3]
            for x, (r, g, b) in enumerate(zip(row[0::3], row[1::3], row[2::3])):
                if r > 200 and 80 < g < 180 and b < 80:
                    xs, ys, n = xs + x, ys + y, n + 1
        out.append((xs / n + 0.5, ys / n + 0.5) if n > 20 else None)  # (a pixel's middle is half way across)
    return out, raw


# the saved video: the object in the middle of the output, however the clip is cropped and turned
parts_dir = os.path.join(WORK, "parts")
os.makedirs(parts_dir)
for name, edits, zoom_mode in (("cropped", dict(crop=(160, 90, 320, 180)), "adaptive"),
                               ("turned and mirrored", dict(rotate=270, hflip=True, crop=(90, 160, 180, 320)),
                                "adaptive"),
                               ("inside the picture", dict(crop=(160, 90, 320, 180)), "inside")):
    c = clip(**edits)
    # (not smoothed: smoothing makes it lag a little behind the object as it speeds up and slows down)
    c.stab.update(track=(mark(1.0), mark(2.5)), follow_zoom=zoom_mode, follow_smoothing=0)
    dw, dh = c.display_size
    s = vc.RenderSettings(dw, dh, Fraction(30), ext=".mkv")
    p = vc.part_spec(caps, c, s, parts_dir)
    assert p['analysis']['kind'] == 'track' and p['moves']['kind'] == 'track'
    vc.run_analysis(caps, p['analysis'], vc.Job(), lambda f: None)
    vc.write_stab_moves(caps, p['moves'], vc.Job())
    vc.Job().run_progress(p['cmd'], p['duration'], lambda f: None)
    middles, raw = object_middles(p['out'], dw, dh)
    seen = [m for m in middles if m is not None]
    assert len(middles) == 120 and len(seen) > 100, (len(middles), len(seen))
    off = [math.hypot(m[0] - dw / 2, m[1] - dh / 2) for m in seen]
    print("saved {}: the object within {:.1f} px of the middle (in {} of {} frames, {} x {})".format(
        name, max(off) if zoom_mode != "inside" else sorted(off)[len(off) // 2], len(seen), len(middles), dw, dh))
    if zoom_mode == "inside":  # it stops at the frame's edges: no black ever shows
        size = dw * dh * 3
        for f in range(len(raw) // size):
            frame = raw[f * size:(f + 1) * size]
            for x, y in ((1, 1), (dw - 2, 1), (1, dh - 2), (dw - 2, dh - 2), (dw // 2, 1), (1, dh // 2)):
                assert sum(frame[(y * dw + x) * 3:(y * dw + x) * 3 + 3]) > 40, ("black at", f, x, y)
        assert sorted(off)[len(off) // 2] < 6, sorted(off)[len(off) // 2]
    else:  # (zoomed in about 2 times here: the tracker's pixel or two shows doubled)
        assert max(off) < 8, max(off)

# a piece of a clip that follows an object (Export Separate Clips) follows it as the whole does
c = clip(crop=(160, 90, 320, 180))
c.stab['track'] = (mark(1.0), mark(2.5))
piece = c.snapshot()
piece.trim_in = 2.0
s = vc.RenderSettings(320, 180, Fraction(30), ext=".mkv")
whole_p, piece_p = vc.part_spec(caps, c, s, parts_dir), vc.part_spec(caps, piece, s, parts_dir, whole=c)
assert piece_p['analysis']['key'] == whole_p['analysis']['key'] and piece_p['moves']['first'] == 60, \
    piece_p['moves']['first']
vc.run_analysis(caps, whole_p['analysis'], vc.Job(), lambda f: None)
read_moves = lambda m: [line.split()[1:] for line in open(vc.write_stab_moves(caps, m, vc.Job()))
                        if not line.startswith("#")]
whole_m, piece_m = read_moves(whole_p['moves']), read_moves(piece_p['moves'])
assert piece_m == whole_m[60:] and len(piece_m) == 60 + vc.TRACK_PAD, (len(piece_m), len(whole_m))
# changing the crop changes the moves (not the track)
c2 = clip(crop=(0, 0, 320, 180))
c2.stab['track'] = c.stab['track']
p2 = vc.part_spec(caps, c2, s, parts_dir)
assert p2['analysis']['key'] == whole_p['analysis']['key'] and p2['moves']['file'] != whole_p['moves']['file']

vc.remove_session_dir()
shutil.rmtree(WORK)
print("follow: OK")
