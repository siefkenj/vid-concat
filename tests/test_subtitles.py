""" subtitles: reading .srt files (forgivingly, in any common encoding), guessing their language from their
names, cutting them with a clip's trim, gathering the clips' files into one track per language, and the
exported video's subtitle tracks (their times, languages, names and which is the default). Run under a display
(xvfb-run). """
import json
import os
import shutil
import subprocess
import sys
from fractions import Fraction

import vctest

vc = vctest.load()
sys.excepthook = sys.__excepthook__  # a failure's traceback on the console (the app reports them with log)
MESSAGES = []
vc.log = lambda *parts: MESSAGES.append(" ".join(str(x) for x in parts))
caps = vc.Caps()
caps.check(vc.Job())
assert caps.ok, caps.problems
WORK = os.path.join(vctest.WORK, "subtitles")
shutil.rmtree(WORK, ignore_errors=True)
os.makedirs(WORK)


def write(name, data):
    path = os.path.join(WORK, name)
    with open(path, "wb") as f:
        f.write(data if isinstance(data, bytes) else data.encode("utf-8"))
    return path


def near(a, b, tol=0.002):
    return abs(a - b) <= tol


# ----- reading: what players accept is read; times to the millisecond, the cues by start

text = ("1\r\n00:00:01,000 --> 00:00:02,500\r\nHello\r\n\r\n"
        "2\r\n00:00:00,250 --> 00:00:00,750 X1:10 X2:20 Y1:5 Y2:9\r\n<i>First</i>, out of order\r\nsecond line\r\n"
        "3\n00:01:02.5 --> 00:01:03.25\nA dot, and short fractions\n"  # (no blank line before the next)
        "4\n1:00:00,000 -> 1:00:01,000\nAn hour in, one digit for the hour\n\n"
        "5\n00:00:09,000 --> 00:00:08,000\nends before it starts: left out\n\n"
        "6\n00:00:10,000 --> 00:00:11,000\n\n")  # (no text: left out)
cues = vc.parse_srt(text)
assert [(round(s, 3), round(e, 3)) for s, e, t in cues] == [(0.25, 0.75), (1.0, 2.5), (62.5, 63.25), (3600, 3601)], cues
assert cues[0][2] == "<i>First</i>, out of order\nsecond line" and cues[2][2] == "A dot, and short fractions", cues

# encodings: UTF-8 (with or without a byte order mark), UTF-16, and Windows-1252 for older files
srt = "1\n00:00:00,000 --> 00:00:01,000\nCafé, naïve — “quotes”\n\n"
for name, data in (("utf8.srt", srt.encode("utf-8")), ("bom.srt", b"\xef\xbb\xbf" + srt.encode("utf-8")),
                   ("utf16.srt", srt.encode("utf-16")), ("cp1252.srt", srt.encode("cp1252")),
                   # (UTF-16 without a byte order mark: told by its zero bytes)
                   ("utf16le.srt", srt.encode("utf-16-le")), ("utf16be.srt", srt.encode("utf-16-be"))):
    got = vc.read_srt(write(name, data))
    assert got[0][2] == "Café, naïve — “quotes”", (name, got)

# a file that isn't subtitles, or isn't there, is a UserError, not a crash
for path in (write("notes.srt", "just some text\n"), os.path.join(WORK, "missing.srt"), vctest.media("pic.jpg")):
    try:
        vc.read_srt(path)
        raise AssertionError("read as subtitles: " + path)
    except vc.UserError as e:
        print("not subtitles:", e)

# read again once the file changes
path = write("changing.srt", "1\n00:00:00,000 --> 00:00:01,000\nbefore\n\n")
assert vc.read_srt(path)[0][2] == "before"
write("changing.srt", "1\n00:00:00,000 --> 00:00:01,000\nafter, longer\n\n")
assert vc.read_srt(path)[0][2] == "after, longer"

# ----- languages: from the name's last words, never from a word in the video's own name

for name, want in (("Film.en.srt", "eng"), ("Film.eng.srt", "eng"), ("Film_French.srt", "fra"),
                   ("Film.fre.srt", "fra"), ("Film.pt-BR.srt", "por"), ("Film.zh-Hans.srt", "zho"),
                   ("Film.de.sdh.srt", "deu"), ("Film.forced.es.srt", "spa"), ("Film.nb.srt", "nor"),
                   ("en.srt", "eng"), ("Spanish.srt", "spa"),
                   ("Film - English.srt", "eng"), ("Film (French).srt", "fra"), ("Film [EN].srt", "eng"),
                   ("Film-German.srt", "deu"), ("Film - English SDH.srt", "eng"), ("Film {es}.srt", "spa"),
                   ("Film.srt", "und"), ("Paris in Spring.srt", "und"), ("Is it on.srt", "und"),
                   ("Film.sdh.srt", "und"), ("My.Holiday.Video.srt", "und"), ("Film.xx.srt", "und"),
                   ("Film.ru.srt", "rus"), ("Film.uk.srt", "ukr"), ("Film.hy.srt", "hye"), ("Film.Armenian.srt", "hye"),
                   # (codes that are English words too, likely at the end of a video's name)
                   ("Trip to the sun.srt", "und"), ("Me in my hat.srt", "und"), ("Cats.so.srt", "und"),
                   ("Ready as.srt", "und")):
    got = vc.guess_language("/somewhere/" + name)
    assert got == want, (name, got, want)
# Matroska marks a language with its ISO 639-2/B code
assert vc.language_tag("fra") == "fre" and vc.language_tag("deu") == "ger" and vc.language_tag("eng") == "eng"
assert vc.language_tag("und") == "und" and vc.language_name("und") == "Unknown language"
assert vc.language_name("deu") == vc.language_name("ger") == "German"
codes = [t for n, t, b, two in vc.LANGUAGES]
assert len(set(codes)) == len(codes) and all(len(c) == 3 for c in codes)
assert [n for n, t, b, two in vc.LANGUAGES] == sorted(n for n, t, b, two in vc.LANGUAGES)


# ----- a trim cuts the subtitles: times from the start of the kept part; lines the trim cuts into, cut short

def probe(name):
    c = vc.Clip(vctest.media(name))
    c.apply_probe(vc.probe_file(caps, c.path, vc.Job()))
    return c


a = probe("a.mp4")  # 5 s, with sound
a.trim_in, a.trim_out = 1.0, 3.5
cues = [(0.2, 0.8, "before"), (0.8, 1.4, "across the start"), (2.0, 2.5, "inside"), (3.3, 4.0, "across the end"),
        (3.6, 4.2, "after")]
got = vc.clip_cues(a, cues)
assert [(round(s, 3), round(e, 3), t) for s, e, t in got] == [
    (0.0, 0.4, "across the start"), (1.0, 1.5, "inside"), (2.3, 2.5, "across the end")], got
pic = probe("pic.jpg")
assert vc.clip_cues(pic, cues) == []

# ----- the tracks: one per language (and name), in the order they first come, over every clip

a_en = write("a.en.srt", "1\n00:00:01,500 --> 00:00:02,000\nA in English\n\n"
                         "2\n00:00:03,000 --> 00:00:04,500\nA's last words, cut by the trim\n\n")
a_fr = write("a.fr.srt", "1\n00:00:01,500 --> 00:00:02,000\nA en français\n\n")
b_en = write("b.en.srt", "1\n00:00:00,500 --> 00:00:01,000\nB in English\n\n")
b_sdh = write("b.en.sdh.srt", "1\n00:00:00,500 --> 00:00:01,000\n[door slams]\n\n")
a.subtitles = ((a_en, vc.guess_language(a_en), "", True), (a_fr, vc.guess_language(a_fr), "", False))
b = probe("b_noaudio.mov")
b.trim_out = 2.0
b.subtitles = ((b_en, "eng", "", False), (b_sdh, "eng", "English SDH", True))
pic.image_duration = 1.0
clips = [a, pic, b]
tracks = vc.subtitle_tracks(clips)
assert [(t['lang'], t['title']) for t in tracks] == [("eng", "English"), ("fra", "French"),
                                                     ("eng", "English SDH")], tracks
assert [c[0] for c in tracks[0]['cues']] == [0, 0, 2] and [c[0] for c in tracks[1]['cues']] == [0], tracks
# the default track: the first with a file marked so (b's SDH is marked too, but English comes first)
assert [t['default'] for t in tracks] == [True, False, False], tracks
a.subtitles = ((a_en, "eng", "", False), a.subtitles[1])
assert [t['default'] for t in vc.subtitle_tracks(clips)] == [False, False, True]
a.subtitles = ((a_en, "eng", "", True), a.subtitles[1])
assert vc.subtitle_names(b) == ["English", "English SDH"]
# a file that can't be read stops the export before it starts
broken = vc.Clip(a.path)
broken.info, broken.subtitles = a.info, ((os.path.join(WORK, "gone.srt"), "eng", "", False),)
try:
    vc.subtitle_tracks([a, broken])
    raise AssertionError("a missing subtitle file was let through")
except vc.UserError as e:
    print("missing file:", e)
# a track with nothing left in the kept parts is left out
cut = vc.Clip(a.path)
cut.info, cut.subtitles, cut.trim_in, cut.trim_out = a.info, ((a_fr, "fra", "", True),), 2.5, 3.0
assert vc.subtitle_tracks([cut]) == []

# times in the joined video: each clip's part starts where the one before ends
out_srt = os.path.join(WORK, "joined.srt")
vc.write_subtitle_track(out_srt, tracks[0], [0.0, 2.5, 3.5])
joined = vc.read_srt(out_srt)
assert [(round(s, 3), round(e, 3), t) for s, e, t in joined] == [
    (0.5, 1.0, "A in English"), (2.0, 2.5, "A's last words, cut by the trim"), (4.0, 4.5, "B in English")], joined
assert vc.srt_time(3723.0456) == "01:02:03,046" and vc.srt_time(-1) == "00:00:00,000"


# ----- the exported video: the tracks, their languages and names, the default, and their times

def render(clips):
    s = vc.RenderSettings(320, 180, Fraction(30), crf=30, preset="ultrafast")
    parts_dir = os.path.join(WORK, "parts")
    os.makedirs(parts_dir, exist_ok=True)
    parts = [vc.part_spec(caps, c, s, parts_dir) for c in clips]
    for p in parts:
        if not os.path.exists(p["out"]):
            vc.Job().run_progress(p["cmd"][:-1] + [p["out"] + ".tmp.mkv"], p["duration"], lambda f: None)
            os.replace(p["out"] + ".tmp.mkv", p["out"])
    lst = os.path.join(WORK, "join.txt")
    vc.write_concat_list(lst, [p["out"] for p in parts])
    tracks = vc.subtitle_tracks(clips)
    offsets = vc.part_offsets(caps, parts, vc.Job())
    subs = []
    for k, t in enumerate(tracks):
        path = os.path.join(WORK, "track-{}.srt".format(k))
        vc.write_subtitle_track(path, t, offsets)
        subs.append((path, t['lang'], t['title'], t['default']))
    out = os.path.join(WORK, "out.mkv")
    vc.Job().run_progress(vc.join_command(caps, s, lst, out, subs=subs), 6, lambda f: None)
    return out, offsets


def tracks_in(path):
    info = json.loads(subprocess.check_output([caps.ffprobe, "-v", "error", "-print_format", "json",
                                               "-show_streams", path]))
    return [st for st in info["streams"] if st["codec_type"] == "subtitle"]


def track_cues(path, k):
    """ a subtitle track's cues, timed from the start of the picture: as in the file (-copyts: not moved by the
    sound's start, which is a little before the picture's with AAC), less the picture's start. (ffmpeg 5 and
    newer start the sound before 0; 4.4 moves every stream on by as much, so the sound starts at 0) """
    srt = subprocess.check_output([caps.ffmpeg, "-v", "error", "-i", path, "-map", "0:s:{}".format(k), "-copyts",
                                   "-f", "srt", "-"]).decode("utf-8")
    v0 = subprocess.check_output([caps.ffprobe, "-v", "error", "-select_streams", "v:0", "-show_entries",
                                  "stream=start_time", "-of", "csv=p=0", path]).decode().strip()
    v0 = float(v0) if v0 not in ("", "N/A") else 0.0
    return [(s - v0, e - v0, t) for s, e, t in vc.parse_srt(srt)]


out, offsets = render(clips)
assert near(offsets[1], 2.5, 0.04) and near(offsets[2], 3.5, 0.04), offsets
subs = tracks_in(out)
got = [(st["codec_name"], st.get("tags", {}).get("language"), st.get("tags", {}).get("title")) for st in subs]
print(got)
assert got == [("subrip", "eng", "English"), ("subrip", "fre", "French"), ("subrip", "eng", "English SDH")], got
# only the default track is on until the viewer picks one
on = [st["disposition"]["default"] for st in subs]
assert on == [1, 0, 0], on
en = track_cues(out, 0)
assert [t for s, e, t in en] == ["A in English", "A's last words, cut by the trim", "B in English"], en
for (s, e, t), (ws, we) in zip(en, [(0.5, 1.0), (2.0, 2.5), (offsets[2] + 0.5, offsets[2] + 1.0)]):
    assert near(s, ws, 0.011) and near(e, we, 0.011), (t, s, e, ws, we)
fr = track_cues(out, 1)
assert [t for s, e, t in fr] == ["A en français"] and near(fr[0][0], 0.5, 0.011), fr
sdh = track_cues(out, 2)
assert [t for s, e, t in sdh] == ["[door slams]"] and near(sdh[0][0], offsets[2] + 0.5, 0.011), sdh
# none marked default: none is on (ffmpeg would otherwise make the first one the default)
for c in clips:
    c.subtitles = tuple(sub[:3] + (False,) for sub in c.subtitles)
out, offsets = render(clips)
assert [st["disposition"]["default"] for st in tracks_in(out)] == [0, 0, 0]
os.remove(out)

# with no subtitles, the command is as it was
s = vc.RenderSettings(320, 180, Fraction(30))
assert not any(x.startswith("-c:s") or x == "-default_mode" for x in vc.join_command(caps, s, "l.txt", "o.mkv"))
# an ffmpeg before 4.4 has no -default_mode: each track's own default flag is all there is
args = vc.subtitle_args(caps, [("x.srt", "eng", "English", True)])
assert args[args.index("-disposition:s:0") + 1] == "default" and ("-default_mode" in args) == caps.mkv_default_mode
old = vc.Caps()
old.encoders, old.mkv_default_mode = caps.encoders, False
assert "-default_mode" not in vc.subtitle_args(old, [("x.srt", "eng", "English", True)])

# a copy's number after the language (as the speech tools number them)
assert vc.guess_language("talk.en.15.srt") == "eng" and vc.guess_language("Film.fr.2.srt") == "fra"
assert vc.guess_language("Film 2.srt") == vc.UNKNOWN_LANGUAGE

# a line's markup over the preview: italic, bold and underlined kept, other tags left out, the rest as text
assert vc.subtitle_markup("<i>Hello</i> & <B>bye</B>") == "<i>Hello</i> &amp; <b>bye</b>"
assert vc.subtitle_markup('<font color="#ff0000">red</font> {\\an8}top < 3') == "red top &lt; 3"
assert vc.subtitle_markup("< u >under</u>") == "<u>under</u>"

# side by side: a row for each of the anchor's lines, with the others' lines that overlap it most (several
# joined), whatever their own times; a line overlapping none of the anchor's has a row of its own
en = [(1.0, 3.0, "One"), (3.0, 6.0, "Two"), (10.0, 11.0, "Three")]
fr = [(1.2, 2.9, "Un"), (3.1, 4.0, "Deux a"), (4.0, 5.5, "Deux b"), (7.0, 8.0, "Seul")]
assert vc.align_cues([en, fr]) == [(1.0, ["One", "Un"]), (3.0, ["Two", "Deux a\nDeux b"]),
                                   (7.0, [None, "Seul"]), (10.0, ["Three", None])], vc.align_cues([en, fr])
# (the one it overlaps most: 2.5..4.5 is mostly in Two)
assert vc.align_cues([en, [(2.5, 4.5, "x")]])[:2] == [(1.0, ["One", None]), (3.0, ["Two", "x"])]
# anchored on the second file: its lines have the rows
assert vc.align_cues([en, fr], anchor=1)[1:3] == [(3.1, [None, "Deux a"]), (4.0, ["Two", "Deux b"])]
assert vc.align_cues([[], []]) == []

shutil.rmtree(WORK)
print("subtitles: OK")
