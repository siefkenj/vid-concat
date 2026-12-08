""" splitting: finding the cuts and proposing where to split (the pieces are saved as Export Video saves a
clip: test_pipeline). Run under a display (xvfb-run). """
import os
import shutil
import subprocess

import vctest

vc = vctest.load()
vc.log = lambda *a: print(*a)
caps = vc.Caps()
caps.check(vc.Job())
assert caps.ok, caps.problems
OUT = os.path.join(vctest.WORK, "split")
shutil.rmtree(OUT, ignore_errors=True)
os.makedirs(OUT)


def frames(f):
    return int(subprocess.check_output(["ffprobe", "-v", "error", "-count_frames", "-select_streams", "v",
                                        "-show_entries", "stream=nb_read_frames", "-of", "csv=p=0", f]).strip())


src = vc.probe_file(caps, vctest.media("cuts.mp4"), vc.Job())
src['path'] = vctest.media("cuts.mp4")
total = frames(src['path'])

# one pass: a score for every frame, a picture of each likely cut, and the keyframes
scores, pics, keys = [], [], []
vc.scene_scores(caps, src, vc.Job(), lambda b, t, k: (scores.extend(b), pics.extend(t), keys.extend(k)))
print("frames", len(scores), "of", total, "| pictures at", [round(t, 3) for t, d in pics], "| keyframes",
      [round(k, 3) for k in keys])
assert len(scores) == total
tw, th = vc.split_thumb_size(src)
assert all(len(d) == tw * th * 3 for t, d in pics)
assert {3.0, 5.5, 7.5} <= {round(t, 3) for t, d in pics}
assert keys and keys[0] == 0.0

times = [t for t, s in scores]
cuts = vc.propose_cuts(times, [s for t, s in scores], 0.3, 1.0, 10.0)
print("cuts", cuts)
# the "life" scene changes a lot right after its cut; the shortest-piece rule keeps just the cut
assert [round(t, 2) for t, s in cuts] == [3.0, 5.5, 7.5], cuts

# a piece's thumbnail (and Auto-Crop's frames) come from the piece, also when it has no keyframe of its own:
# not the next keyframe after it, nor the video's first one
for lo, hi in ((3.6, 5.4), (8.0, None)):
    t = lo + 0.18
    fast = vc.extract_rgb(caps, src['path'], src['video_index'], t, 64, 36, vc.Job(), accurate=False, kept=(lo, hi))
    exact = vc.extract_rgb(caps, src['path'], src['video_index'], t, 64, 36, vc.Job())
    unkept = vc.extract_rgb(caps, src['path'], src['video_index'], t, 64, 36, vc.Job(), accurate=False)
    assert fast == exact != unkept, ("piece", lo, hi)
# a piece with a keyframe in it still gets the quick one
fast = vc.extract_rgb(caps, src['path'], src['video_index'], 5.0, 64, 36, vc.Job(), accurate=False, kept=(4.0, 7.0))
assert fast == vc.extract_rgb(caps, src['path'], src['video_index'], 5.5, 64, 36, vc.Job())

# the analysis' store: the graph's bins, and the cap on pictures (the weakest go first)
d = vc.SplitData(100)
d.set_duration(10.0)
old_max, vc.SPLIT_THUMB_MAX = vc.SPLIT_THUMB_MAX, 3
d.add([(1.0, 0.5), (2.0, 0.9), (3.0, 0.2), (4.0, 0.7)], [(1.0, b"a"), (2.0, b"b"), (3.0, b"c"), (4.0, b"d")], [0.0])
vc.SPLIT_THUMB_MAX = old_max
assert sorted(d.pics) == [1.0, 2.0, 4.0], sorted(d.pics)
bins, duration, reached, origin = d.graph_state()
assert duration == 10.0 and reached == 4.0 and bins[20] == 0.9, (duration, reached, bins[20])
d.add([(15.0, 0.4)], [], [])  # longer than the file said: the graph is rescaled
bins, duration, reached, origin = d.graph_state()
assert duration > 15.0 and max(bins) == 0.9, (duration, max(bins))

# only a trimmed part (2 s to 9 s): just its frames are read, with the video's own times
part, part_keys = [], []
vc.scene_scores(caps, src, vc.Job(), lambda b, t, k: (part.extend(b), part_keys.extend(k)), span=(2.0, 9.0))
pt = [t for t, s in part]
print("part: frames", len(part), "from", pt[0], "to", pt[-1], "| keyframes", part_keys)
assert abs(len(part) - 210) <= 1 and abs(pt[0] - 2.0) < 0.002 and pt[-1] < 9.0, (len(part), pt[0], pt[-1])
for t, sc in part:  # the same frames, with the same scores, as in the whole video
    i = min(range(len(times)), key=lambda i: abs(times[i] - t))
    assert abs(times[i] - t) < 0.002 and (abs(scores[i][1] - sc) < 0.02 or t < 2.05), (t, sc, scores[i])
assert all(2.0 - 0.002 <= k < 9.0 for k in part_keys), part_keys
# trimmed only at its start: read on to the video's real end
tail = []
vc.scene_scores(caps, src, vc.Job(), lambda b, t, k: tail.extend(b), span=(2.0, None))
assert abs(tail[0][0] - 2.0) < 0.002 and abs(tail[-1][0] - times[-1]) < 0.002, (tail[0], tail[-1], times[-1])
cuts = vc.propose_cuts(pt, [s for t, s in part], 0.3, 1.0, 9.0, start=2.0)
assert [round(t, 2) for t, s in cuts] == [3.0, 5.5, 7.5], cuts
# and no cut closer than the shortest piece to the part's start or end
cuts = vc.propose_cuts(pt, [s for t, s in part], 0.3, 1.5, 9.0, start=2.0)
assert [round(t, 2) for t, s in cuts] == [5.5, 7.5], cuts
d = vc.SplitData(100)
d.set_duration(9.0, 2.0)
d.add([(2.0, 0.1), (5.5, 0.8), (8.9, 0.6)], [], [])
bins, duration, reached, origin = d.graph_state()
assert origin == 2.0 and bins[50] == 0.8 and bins[98] == 0.6 and bins[0] == 0.1, (origin, bins[0], bins[50], bins[98])

shutil.rmtree(OUT)
print("split: OK")
