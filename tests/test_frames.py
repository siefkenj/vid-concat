""" the editor's frames are exact: the times of a video's frames read from its packets (FrameTable) are those
of the frames ffmpeg decodes, and seeking to frame k (alone, or for a run of frames from it) gives the very
picture of frame k, also where frames are unevenly spaced, one is missing, or the file starts after 0. """
import os
import subprocess
import sys

import vctest

vc = vctest.load()
caps = vc.Caps()
caps.check(vc.Job())
W, H = 64, 36
failures = []

os.makedirs(vctest.WORK, exist_ok=True)
late = os.path.join(vctest.WORK, "late_start.mkv")  # its timestamps start at 1.5 s
if not os.path.exists(late):
    subprocess.run(["ffmpeg", "-nostdin", "-loglevel", "error", "-y", "-f", "lavfi", "-i",
                    "testsrc2=size=320x240:rate=25:duration=2", "-output_ts_offset", "1.5", "-c:v", "libx264",
                    "-preset", "veryfast", "-pix_fmt", "yuv420p", late], check=True)


def check(name, path, index=0):
    table = vc.read_frame_table(caps, path, index, vc.Job())
    if table is None or len(table) <= 10:  # (what ffprobe said, to tell why)
        out = subprocess.run([caps.ffprobe, "-v", "error", "-select_streams", str(index), "-show_entries",
                              "format=start_time:stream=time_base:packet=pts,flags", "-of", "compact", path],
                             capture_output=True, text=True)
        lines = out.stdout.splitlines()
        raise AssertionError((name, "no frame times", len(table or ()), out.returncode, out.stderr[-300:],
                              [l for l in lines if not l.startswith("packet")][:8], lines[:6], lines[-4:]))
    # every frame, in order, decoded from the start without seeking
    frames = []
    vc.extract_run(caps, path, index, 0.0, 100000, W, H, vc.Job(), lambda t, d: frames.append((t, d)))
    assert len(frames) == len(table), (name, "frames decoded", len(frames), "frame times", len(table))
    for k, (t, _) in enumerate(frames):
        assert table.frame_of(t) == k, (name, "frame", k, "decoded at", t, "but the table has", table.times[k])
    ks = sorted(set(range(0, len(table), max(1, len(table) // 12))) | {1, len(table) - 2, len(table) - 1})
    for k in ks:
        got = vc.extract_rgb(caps, path, index, table.seek_time(k), W, H, vc.Job())
        assert got == frames[k][1], (name, "the still of frame", k, "isn't that frame")
        # a step on from it (frame k + 1) is a different picture: testsrc2 changes every frame
        if k + 1 < len(table):
            assert frames[k + 1][1] != frames[k][1], (name, "frames", k, k + 1, "look the same")
    for k in [k for k in ks if k + 3 <= len(table)]:
        run = []
        vc.extract_run(caps, path, index, table.seek_time(k), 3, W, H, vc.Job(), lambda t, d: run.append((t, d)))
        assert [table.frame_of(t) for t, _ in run] == [k, k + 1, k + 2], (name, "run from", k, [t for t, _ in run])
        assert [d for _, d in run] == [d for _, d in frames[k:k + 3]], (name, "the run from", k, "isn't those frames")
    return table, frames


for name in ("vfr.mp4", "a.mp4", "b_noaudio.mov", "open_gop.mkv", "rot.mp4", late):
    path = name if os.path.isabs(name) else vctest.media(name)
    try:
        table, frames = check(os.path.basename(name), path)
        print("ok   {} ({} frames)".format(os.path.basename(name), len(table)))
    except AssertionError as e:
        failures.append(name)
        print("FAIL {}: {}".format(os.path.basename(name), e))

# where the frames are unevenly spaced, stepping by 1/fps (as before) lands on the wrong frames: frame times
# show it is so for this clip, so the test above means something
table = vc.read_frame_table(caps, vctest.media("vfr.mp4"), 0, vc.Job())
by_fps = [table.at(table.times[k] + 1 / 30) for k in range(len(table) - 1)]
assert any(n != k + 1 for k, n in enumerate(by_fps)), "vfr.mp4's frames are evenly spaced after all"

# a picture, or a file without frames, has no table to go by
assert vc.read_frame_table(caps, vctest.media("pic.jpg"), 0, vc.Job()) is None or \
    len(vc.read_frame_table(caps, vctest.media("pic.jpg"), 0, vc.Job())) < 2

if failures:
    print("FAILED: " + ", ".join(failures))
    sys.exit(1)
print("all frame checks passed")
