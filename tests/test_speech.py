""" the speech tools: subtitles from what is said. Without them installed: telling a text's language, laying
words out as subtitles (line length, pauses, sentences, speakers' turns), word fixes, timing a translation and a
script by the words heard, the translation models' list, downloads (carried on, checked), and reading and running
a translation model (a tiny made-up one). With them installed (VC_TEST_SPEECH=the speech folder, as
~/.config/vid-combine; tests/run.sh speech-live installs them in tests/.work/speech-tools), the real thing: a video of two
people talking transcribed, its speakers told apart, translated, a script timed to it and late subtitles put
right. Run under a display (xvfb-run). """
import gzip
import hashlib
import http.server
import json
import os
import shlex
import inspect
import shutil
import struct
import subprocess
import sys
import threading
import time

import vctest

vc = vctest.load()
sys.excepthook = sys.__excepthook__
MESSAGES = []
vc.log = lambda *parts: MESSAGES.append(" ".join(str(x) for x in parts))
WORK = os.path.join(vctest.WORK, "speech")
shutil.rmtree(WORK, ignore_errors=True)
os.makedirs(WORK)
HOME = os.path.join(WORK, "home")  # the speech folder of the tests without the tools
os.environ["VIDCOMBINE_AI_DIR"] = HOME
vc._nvidia[:] = [False]


def near(a, b, tol=0.01):
    return abs(a - b) <= tol


def W(text, start, end, speaker=None):
    return (text, start, end, speaker)


# ----- languages

assert vc.two_letter("eng") == "en" and vc.two_letter("fre") == "fr" and vc.two_letter("und") == ""
assert vc.three_letter("de") == "deu" and vc.three_letter("nb") == "nor" and vc.three_letter("xx") == "und"
for lang, text in (("en", "The cat sat on the mat and it was happy with that."),
                   ("fr", "Le chat est sur le tapis et il ne veut pas partir avec nous."),
                   ("de", "Die Katze ist nicht auf dem Tisch und sie will auch nicht."),
                   ("es", "El gato está en la mesa y no quiere irse con los niños."),
                   ("it", "Il gatto è sul tavolo e non vuole andare con gli altri."),
                   ("pt", "O gato está na mesa e não quer ir com você para casa."),
                   ("nl", "De kat zit op de mat en het is niet de bedoeling dat we gaan."),
                   ("pl", "Kot jest na stole i nie chce się ruszyć, ale to już nic."),
                   ("el", "Η γάτα κάθεται στο χαλί."), ("ar", "القطة تجلس على السجادة."),
                   ("zh", "猫坐在垫子上。"), ("ja", "猫がマットの上に座っています。"),
                   ("ko", "고양이가 매트 위에 앉아 있습니다."), ("vi", "Con mèo ngồi trên tấm thảm.")):
    assert vc.guess_text_language(text) == lang, (lang, vc.guess_text_language(text))
assert vc.guess_text_language("123 !?") == "" and vc.guess_text_language("") == ""
assert vc.text_width("abc") == 3 and vc.text_width("日本語") == 6 and vc.text_width("한국") == 4

# ----- laying words out as subtitles

lines = vc.layout_lines("one two three four five six seven eight nine ten".split(), True, 30, 2)
assert lines == ["one two three four five", "six seven eight nine ten"], lines  # (as even as can be)
lines = vc.layout_lines("Well, I think that we should go now before it rains".split(), True, 42, 2)
assert len(lines) == 2 and all(len(l) <= 42 for l in lines), lines
assert vc.layout_lines(["short"], True, 42, 2) == ["short"]
# a comma ends a line rather than elsewhere, when that is about as even
assert vc.layout_lines("We went home, and then we ate".split(), True, 20, 2) == ["We went home,", "and then we ate"], \
    vc.layout_lines("We went home, and then we ate".split(), True, 20, 2)

# a sentence of 20 words, 0.3 s each, then a pause, then another
words = [W("word{}".format(i) + ("." if i == 19 else ""), i * 0.3, i * 0.3 + 0.25) for i in range(20)]
words += [W("after", 8.0, 8.4), W("the", 8.4, 8.6), W("pause.", 8.6, 9.0)]
cues = vc.words_to_cues(words, {"chars": 42, "lines": 2, "longest": 6.0, "shortest": 1.0}, "en")
for s, e, text in cues:
    assert all(len(l) <= 42 for l in text.split("\n")) and len(text.split("\n")) <= 2, text
    assert e - s <= 6.0 + 0.31, (s, e, text)
assert [c[2].split()[0] for c in cues if "after" in c[2]] == ["after"]  # (the pause started a subtitle)
assert all(a[1] <= b[0] for a, b in zip(cues, cues[1:])), cues  # (none overlaps the next)
assert " ".join(c[2].replace("\n", " ") for c in cues).split() == [w[0] for w in words]  # (every word, in order)
# a short one stays up long enough, unless the next comes first
cues = vc.words_to_cues([W("Hi.", 1.0, 1.2), W("Next", 5.0, 5.5)], {"shortest": 1.5})
assert near(cues[0][1], 2.5) and cues[0][2] == "Hi.", cues
cues = vc.words_to_cues([W("Hi.", 1.0, 1.2), W("Next", 2.1, 2.4)], {"shortest": 1.5})
assert len(cues) == 2 and near(cues[0][1], 2.06), cues
# a sentence ends a subtitle once it has been up long enough; "Yeah." alone is too short
cues = vc.words_to_cues([W("Yeah.", 0.0, 0.3), W("Sure.", 0.35, 0.6), W("Then", 0.7, 1.4), W("we", 1.4, 1.6)], {})
assert cues[0][2] == "Yeah. Sure. Then we", cues
cues = vc.words_to_cues([W("It", 0.0, 0.6), W("rained.", 0.6, 1.2), W("Then", 1.3, 1.6)], {})
assert [c[2] for c in cues] == ["It rained.", "Then"], cues
# speakers: a turn starts a subtitle, with the speaker's name when asked (counted in the line's length)
said = [W("Hello", 0, 0.5, 3), W("there.", 0.5, 0.9, 3), W("Hi", 1.0, 1.3, 7), W("back", 1.3, 1.6, 7),
        W("again", 1.7, 2.0, 3)]
cues = vc.words_to_cues(said, {"speaker_names": True}, "en", speakers=True)
assert [c[2] for c in cues] == ["Speaker 1: Hello there.", "Speaker 2: Hi back", "Speaker 1: again"], cues
cues = vc.words_to_cues(said, {"speaker_names": False}, "en", speakers=True)
assert [c[2] for c in cues] == ["Hello there.", "Hi back", "again"], cues
long = [W("w{:02d}".format(i), i * 0.2, i * 0.2 + 0.15, 0) for i in range(40)]
for s, e, text in vc.words_to_cues(long, {"chars": 30, "speaker_names": True}, "en", speakers=True):
    assert all(len(l) <= 30 for l in text.split("\n")), text
# Chinese and Japanese: no spaces, a wide character counts two
cues = vc.words_to_cues([W(ch, i * 0.2, i * 0.2 + 0.2) for i, ch in enumerate("今日はとても良い天気ですね。明日も晴れるでしょう。")],
                        {"chars": 16, "lines": 2}, "ja")
assert all(" " not in c[2] and all(vc.text_width(l) <= 16 for l in c[2].split("\n")) for c in cues), cues
assert "".join(c[2].replace("\n", "") for c in cues) == "今日はとても良い天気ですね。明日も晴れるでしょう。"

# ----- word fixes

fixed = vc.apply_fixes([W("Hi", 0, 1), W("jon,", 1, 2), W("open", 2, 3), W("AI.", 3, 4)],
                       [("Jon", "John"), ("open ai", "OpenAI"), ("", "x")])
assert [w[0] for w in fixed] == ["Hi", "John,", "OpenAI."] and fixed[2][1:3] == (2, 4), fixed
assert vc.parse_fixes("Jon = John\n  open ai -> OpenAI\nbad line\nSpeaker 1 → Anna\n") == \
    [("Jon", "John"), ("open ai", "OpenAI"), ("Speaker 1", "Anna")]
assert vc.parse_fixes(vc.fixes_text([("a", "b"), ("c d", "e")])) == [("a", "b"), ("c d", "e")]

# ----- sentences, and timing a translation

words = [W("One", 0, 0.5), W("two.", 0.5, 1.0), W("Three", 1.1, 1.5), W("four", 3.5, 4.0), W("five", 4.0, 4.5, 1)]
assert vc.sentences_from_words(words) == [[0, 1], [2], [3], [4]]  # (a full stop, a pause, a new speaker)
assert vc.split_tokens(" Hello  there ", "en") == ["Hello", "there"]
assert vc.split_tokens("你好，世界。", "zh") == ["你", "好，", "世", "界。"]
source = [W("aaaa", 0.0, 1.0, 2), W("bbbb", 3.0, 4.0, 2)]  # (a pause between them)
spread = vc.spread_tokens(["xx", "yy", "zz", "ww"], source)
assert near(spread[0][1], 0.0) and near(spread[-1][2], 4.0) and all(w[3] == 2 for w in spread), spread
assert near(spread[1][2], 1.0) and near(spread[2][1], 3.0), spread  # (the pause stays a pause)
assert all(a[1] <= b[1] for a, b in zip(spread, spread[1:]))
cw = vc.cue_words([(1.0, 3.0, "<i>a</i> b"), (5.0, 6.0, "c")], "en")
assert [w[0] for w in cw] == ["a", "b", "c"] and near(cw[0][1], 1.0) and near(cw[1][2], 3.0) and near(cw[2][1], 5.0)
kept = vc.words_in_cues([W("un", 1.0, 1.5), W("deux", 1.5, 2.9), W("trois", 5.0, 6.0)],
                        [(1.0, 3.0, "a b"), (4.0, 4.5, "nothing"), (5.0, 6.0, "c")])
assert kept == [(1.0, 3.0, "un deux"), (5.0, 6.0, "trois")], kept
wrapped = vc.words_in_cues([W("w{}".format(i), 0, 1) for i in range(30)], [(0.0, 3.0, "x")], True, {"chars": 20})
assert all(len(l) <= 20 for l in wrapped[0][2].split("\n")) and wrapped[0][2].count("\n") >= 4, wrapped
assert vc.assign_speakers([W("a", 0, 1), W("b", 5, 6), W("c", 9, 9.5)], [(0, 2, 0), (4.5, 7, 1)]) == \
    [("a", 0, 1, 0), ("b", 5, 6, 1), ("c", 9, 9.5, 1)]
assert vc.assign_speakers([W("a", 0, 1)], []) == [("a", 0, 1, None)]

# ----- a script timed by the words heard

heard = [W("Hello", 1.0, 1.4), W("there", 1.4, 1.8), W("Jon", 2.0, 2.4), W("how", 3.0, 3.2), W("are", 3.2, 3.4),
         W("you", 3.4, 3.8)]
units, owner = vc.script_units(["Hello there, John.", "How are you?"], "en")
assert units == ["Hello", "there,", "John.", "How", "are", "you?"] and owner == [0, 0, 0, 1, 1, 1]
times, runs = vc.match_script(units, heard)
assert times[0] == (1.0, 1.4) and times[3] == (3.0, 3.2) and times[5] == (3.4, 3.8), times
assert runs == [(2, 3, 1.8, 3.0)] and times[2] == (1.8, 3.0), (runs, times)  # ("John" between its neighbours)
cues = vc.retime_cues([(10, 12, "Hello there, John."), (20, 21, "How are you?")], times, owner)
assert near(cues[0][0], 1.0) and cues[0][1] <= 3.0 - 0.039 + 1e-9 and near(cues[1][0], 3.0) and near(cues[1][1], 4.1)
assert cues[0][2] == "Hello there, John." and cues[1][2] == "How are you?"
times, runs = vc.match_script(["Before", "Hello"], heard[:1])  # (a word before the first heard one)
assert times[1] == (1.0, 1.4) and times[0][1] <= 1.0 and times[0][0] >= 0, times
script = os.path.join(WORK, "script.txt")
with open(script, "w") as f:
    f.write("First paragraph\nstill first.\n\nSecond one.\n")
assert vc.read_script(script) == ([(0.0, 0.0, "First paragraph still first."), (0.0, 0.0, "Second one.")], False)
with open(script, "w") as f:
    f.write("Line one\nLine two\n")
assert [c[2] for c in vc.read_script(script)[0]] == ["Line one", "Line two"]

# ----- the translation models' list: Firefox's model for each pair, through English when neither is English

registry = {"baseUrl": "http://example", "models": {
    "fr-en": [{"releaseStatus": "Release", "architecture": "base-memory", "files": {"model": {"path": "a"}}}],
    "en-de": [{"releaseStatus": None, "architecture": "base", "files": {}},
              {"releaseStatus": "Release Android", "architecture": "tiny", "files": {}},
              {"releaseStatus": "Release Desktop", "architecture": "base", "files": {"model": {"path": "b"}}}],
    "en-nb": [{"releaseStatus": "Nightly", "architecture": "tiny", "files": {"model": {"path": "c"}}}],
    "de-en": [{"releaseStatus": None, "architecture": "tiny", "files": {}}]}}
assert vc.translate_entry(registry, "en", "de")["files"]["model"]["path"] == "b"
assert vc.translate_entry(registry, "en", "no")["files"]["model"]["path"] == "c"  # (Norwegian is Bokmål)
assert vc.translate_entry(registry, "de", "en") is None and vc.translate_entry(None, "fr", "en") is None
assert vc.translation_steps("fr", "de") == [("fr", "en"), ("en", "de")] and vc.translation_steps("en", "fr") == [("en", "fr")]
assert vc.translation_steps("fr", "fr") == []
assert vc.can_translate(registry, "fr", "de") and not vc.can_translate(registry, "de", "fr")
assert vc.translate_targets(registry, "fr") == ["en", "de", "no"] and vc.translate_targets(registry) == ["en", "de", "no"]
assert vc.translate_targets(registry, "en") == ["de", "no"]

# ----- the speech folder: settings, what would be downloaded, subtitles made from words. Only the tools and
# models are kept on disk: the choices are in memory, and what is made in this run's RAM folder

assert vc.speech_dir("x") == os.path.join(HOME, "x")
st = vc.speech_settings()
assert st["lines"] == vc.DEFAULT_LINES and st["fixes"] == []
vc.save_speech_settings(lines=dict(vc.DEFAULT_LINES, chars=30), fixes=[("a", "b")], model="full")
st = vc.speech_settings()
assert st["lines"]["chars"] == 30 and st["fixes"] == [("a", "b")] and st["model"] == "full"
assert not os.path.exists(vc.speech_dir("speech.json"))  # (only for this run)
need = vc.speech_downloads(["transcribe", "speakers", "translate"], "nano", [("fr", "de")], registry)
names = [what for what, n in need]
assert names[0].startswith("Python packages (torch, transformers, sherpa-onnx, sentencepiece)") or \
    names[0].startswith("Python packages"), names
assert "The Transcribe 2 Nano speech model" in names and "Speaker models" in names, names
assert "Translation from French to English" in names and "Translation from English to German" in names, names
assert vc.speech_installed() == set() and not vc.transcribe_model_ready("nano")
assert vc.downloads_note([]) == "" and "GB" in vc.downloads_note(need)

# Whisper, for the languages Transcribe 2 doesn't hear
assert vc.model_for_language("nano", "ru") == "whisper" and vc.model_for_language("full", "fr") == "full"
assert vc.model_for_language("nano", None) == "nano" and vc.model_for_language("nano", "xx") == "nano"
assert vc.model_for_language("whisper", "fr") == "whisper" and set(vc.SPEECH_LANGS) <= set(vc.WHISPER_LANGS)
langs = vc.speech_languages()
assert "ru" in langs and "uk" in langs and "nn" not in langs and len(langs) == len(set(langs)), langs
assert all(vc.three_letter(c) != vc.UNKNOWN_LANGUAGE for c in langs)
assert vc.model_note("nano", "ru") == "Transcribe 2 Nano doesn't hear Russian: Whisper large-v3 turbo is used."
assert vc.model_note("nano", "fr") == vc.model_note("whisper", "fr") == vc.model_note("nano", None) == ""
assert [w for w, n in vc.speech_downloads(["transcribe"], "whisper")][-1] == "The Whisper large-v3 turbo speech model"
# (its words, as the pipeline gives them: a space before each, and the last one's end sometimes unknown)
words = vc._w_whisper_words([{"text": " Привет", "timestamp": (0.5, 0.9)}, {"text": " ", "timestamp": (1.0, 1.1)},
                             {"text": " мир.", "timestamp": (1.0, None)}, {"text": " да", "timestamp": (9.9, 10.5)}],
                            10.0, 20.0)
assert words == [["Привет", 10.5, 10.9], ["мир.", 11.0, 11.3], ["да", 19.9, 20.0]], words
assert "th" in vc.UNSPACED_LANGS and vc.split_tokens("สวัสดี ครับ", "th")[0] == "ส"

# what earlier versions left beside the tools (transcripts, subtitles, choices) is removed at start-up;
# the tools and models stay
for d in ("subtitles", "transcripts", "models"):
    os.makedirs(vc.speech_dir(d), exist_ok=True)
    open(vc.speech_dir(d, "x"), "w").close()
open(vc.speech_dir("speech.json"), "w").close()
vc.remove_stale_temporary_files()
assert sorted(os.listdir(vc.speech_dir())) == ["models"] and "x" in os.listdir(vc.speech_dir("models")), \
    os.listdir(vc.speech_dir())
os.remove(vc.speech_dir("models", "x"))

# OpenCV: when this Python has none, the one downloaded into the tools' environment, which then tracks
assert [w for w, n in vc.speech_downloads(["opencv"])] == ["Python packages (OpenCV)"]
fake_bin = os.path.join(WORK, "fake-bin")
os.makedirs(fake_bin, exist_ok=True)
none = os.path.join(fake_bin, "python-without-cv2")
with open(none, "w") as f:
    f.write("#!/bin/sh\necho \"no OpenCV for Python: No module named 'cv2'\"\n")
os.chmod(none, 0o755)
os.makedirs(vc.speech_dir("python", "bin"), exist_ok=True)
with open(vc.speech_python(), "w") as f:  # (the tools' Python: this one, as if OpenCV were downloaded)
    f.write("#!/bin/sh\nexec {} \"$@\"\n".format(shlex.quote(sys.executable)))
os.chmod(vc.speech_python(), 0o755)
caps, real_exe = vc.Caps(), sys.executable
try:
    sys.executable = none
    caps.check_tracker(vc.Job())
    assert caps.tracker is None and "cv2" in caps.tracker_problem and caps.can_download_opencv()
    assert vc.track_worker_cmd("--x")[0] == none
    have_cv2 = subprocess.run([real_exe, "-c", "import cv2"], capture_output=True).returncode == 0
    with open(vc.speech_dir("python", "installed.json"), "w") as f:
        json.dump({"opencv": list(vc.SPEECH_PACKAGES["opencv"])}, f)
    assert "opencv" in vc.speech_installed()
    caps.check_tracker(vc.Job())
    if have_cv2:
        assert caps.tracker and not caps.can_download_opencv(), caps.tracker_problem
        assert vc.track_worker_cmd("--x")[0] == vc.speech_python()
    else:
        assert caps.tracker is None and "the downloaded one doesn't work" in caps.tracker_problem
finally:
    sys.executable = real_exe
    vc._tracker_python[:] = []
    shutil.rmtree(vc.speech_dir("python"))

clip = vc.Clip(os.path.join(WORK, "My Film.mp4"))
path = vc.new_subtitle_path(clip.path, "en")
assert os.path.basename(path) == "My Film.en.srt" and os.path.dirname(path) == vc.made_subtitles_dir()
assert path.startswith(vc.ram_root() + os.sep) and vc.is_made_subtitles(path)
meta = {"version": 1, "kind": "speech", "lang": "en", "speakers": True,
        "words": [list(w) for w in [W("Hello", 0.5, 0.9, 0), W("Jon.", 0.9, 1.4, 0), W("Hi.", 2.0, 2.5, 1)]]}
cues = vc.make_speech_subtitles(path, meta, {"chars": 42, "lines": 2, "longest": 6, "shortest": 1,
                                             "speaker_names": True}, [("Jon", "John")])
assert [c[2] for c in vc.read_srt(path)] == ["Speaker 1: Hello John.", "Speaker 2: Hi."], vc.read_srt(path)
assert vc.subtitle_meta(path)["lines"]["chars"] == 42 and not vc.subtitle_meta(path)["edited"]
assert os.path.basename(vc.new_subtitle_path(clip.path, "en")) == "My Film.en.2.srt"
vc.mark_subtitles_edited(path)
assert vc.subtitle_meta(path)["edited"]
assert vc.subtitle_meta(script) is None  # (a file of its own, not the speech tools')
cues = vc.make_speech_subtitles(path, dict(meta, cues=[[0.0, 1.5, "x"], [1.8, 3.0, "y"]]), fixes=[])
assert cues == [(0.0, 1.5, "Hello Jon."), (1.8, 3.0, "Hi.")], cues  # (the times of what it was made from)
cues = vc.make_speech_subtitles(path, dict(meta, keep_text=True, cues=[[0.2, 1.0, "As <i>it</i> was"]]))
assert cues == [(0.2, 1.0, "As <i>it</i> was")], cues
try:
    vc.make_speech_subtitles(path, dict(meta, words=[]))
    raise AssertionError("no words, no subtitles")
except vc.UserError:
    pass

# progress of a task of steps
seen = []
P = vc.Progress(lambda f, text: seen.append((round(f, 3), text)), {"a": 1, "b": 3})
P.step("a", "A")
P.f(0.5)
P.step("b", "B")
P.f(0.5, "B half")
assert seen == [(0.0, "A"), (0.125, "A"), (0.25, "B"), (0.625, "B half")], seen


# ----- downloads: whole or not at all, carried on where they stopped, checked

class Files(http.server.BaseHTTPRequestHandler):
    files = {}
    served = []

    def do_GET(self):
        data = self.files.get(self.path)
        if data is None:
            self.send_error(404)
            return
        rng = self.headers.get("Range")
        start = int(rng.split("=")[1].split("-")[0]) if rng else 0
        self.served.append((self.path, start))
        self.send_response(206 if rng else 200)
        self.send_header("Content-Length", str(len(data) - start))
        self.end_headers()
        try:
            self.wfile.write(data[start:])
        except ConnectionError:
            pass  # (a download stopped part way, as asked)

    def log_message(self, *args):
        pass


server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Files)
threading.Thread(target=server.serve_forever, daemon=True).start()
url = "http://127.0.0.1:{}".format(server.server_address[1])
blob = os.urandom(3 * 2**20 + 123)
Files.files = {"/blob": blob, "/blob.gz": gzip.compress(blob), "/registry": json.dumps(registry).encode()}
sha = hashlib.sha256(blob).hexdigest()
dst = os.path.join(WORK, "blob")
progress = []
vc.download(url + "/blob", dst, vc.Job(), lambda f, got, total: progress.append(f), sha256=sha)
assert open(dst, "rb").read() == blob and progress[-1] == 1.0 and not os.path.exists(dst + ".part")
with open(dst + ".part", "wb") as f:  # (an earlier try stopped part way)
    f.write(blob[:2**20])
Files.served[:] = []
vc.download(url + "/blob", dst, vc.Job(), sha256=sha)
assert open(dst, "rb").read() == blob and Files.served == [("/blob", 2**20)], Files.served
os.remove(dst)
vc.download(url + "/blob.gz", dst, vc.Job(), sha256=sha, gunzip=True)
assert open(dst, "rb").read() == blob
try:
    vc.download(url + "/blob", os.path.join(WORK, "bad"), vc.Job(), sha256="0" * 64)
    raise AssertionError("a damaged download is refused")
except vc.UserError as e:
    assert "damaged" in str(e) and not os.path.exists(os.path.join(WORK, "bad.part"))
try:
    vc.download(url + "/missing", os.path.join(WORK, "missing"), vc.Job())
    raise AssertionError("a missing file is told about")
except vc.UserError as e:
    assert "404" in str(e)
job = vc.Job()
job.cancel()
try:
    vc.download(url + "/blob", os.path.join(WORK, "cancelled"), job)
    raise AssertionError("cancelled")
except vc.Cancelled:
    pass
vc.TRANSLATE_REGISTRY_URL = url + "/registry"
assert vc.translate_registry() is None  # (none kept, and not read without a job)
assert vc.translate_registry(vc.Job())["baseUrl"] == "http://example" and vc.translate_registry() is not None
server.shutdown()


# ----- a translation model: Marian's file (weights as 8-bit numbers and their scales), run greedily

try:
    import numpy as np
except ImportError:
    np = None


def marian_file(path, d=8, vocab=12, ffn=16, seed=1):
    """ a tiny made-up model in Marian's format, and the weights it should read back as """
    rng = np.random.default_rng(seed)
    tensors, want, qa = [], {}, {}

    def f32(name, shape, scale=0.3):
        a = rng.normal(0, scale, shape).astype(np.float32)
        tensors.append((name, 0x404, shape, a.tobytes()))
        want[name] = a

    def i8(name, shape, transposed=True, mult=None):
        a = rng.integers(-127, 128, shape).astype(np.int8)
        scale = 127.0 / 0.4
        stored = np.ascontiguousarray(a.T if transposed else a)
        tensors.append((name, 0x4101, shape, stored.tobytes() + struct.pack("<f", scale) + b"\0" * 252))
        want[name] = a.astype(np.float32) / scale
        if mult:
            tensors.append((name + "_QuantMultA", 0x404, (1, 1), struct.pack("<f", mult) + b"\0" * 252))
            qa[name] = mult

    def ln(prefix):
        tensors.append((prefix + "_ln_scale", 0x404, (1, d), np.ones(d, np.float32).tobytes()))
        tensors.append((prefix + "_ln_bias", 0x404, (1, d), np.zeros(d, np.float32).tobytes()))
        want[prefix + "_ln_scale"], want[prefix + "_ln_bias"] = np.ones((1, d), np.float32), np.zeros((1, d), np.float32)

    def attention(p):
        for m in "qkvo":
            i8("{}_W{}".format(p, m), (d, d), mult=20.0)
            f32("{}_b{}".format(p, m), (1, d), 0.05)
        ln(p + "_Wo")

    def feed(p):
        i8(p + "_W1", (d, ffn), mult=15.0)
        f32(p + "_b1", (1, ffn), 0.05)
        i8(p + "_W2", (ffn, d), mult=15.0)
        f32(p + "_b2", (1, d), 0.05)
        ln(p + "_ffn")
    i8("Wemb", (vocab, d), transposed=False)
    tensors.append(("Wemb_QuantMultA", 0x4101, (1, 1), struct.pack("<b", 100) + struct.pack("<f", 10.0) + b"\0" * 251))
    qa["Wemb"] = 10.0
    attention("encoder_l1_self")
    feed("encoder_l1_ffn")
    i8("decoder_l1_rnn_W", (d, d), mult=20.0)
    i8("decoder_l1_rnn_Wf", (d, d), mult=20.0)
    f32("decoder_l1_rnn_bf", (1, d), 0.05)
    ln("decoder_l1_rnn_ffn")
    attention("decoder_l1_context")
    feed("decoder_l1_ffn")
    f32("decoder_ff_logit_out_b", (1, vocab), 0.05)
    yml = ("type: transformer\ndim-emb: {}\ntransformer-heads: 2\nenc-depth: 1\ndec-depth: 1\n"
           "transformer-decoder-autoreg: rnn\ndec-cell: ssru\ntransformer-postprocess: dan\n"
           "transformer-preprocess: \"\"\ntransformer-postprocess-emb: d\ntransformer-postprocess-top: \"\"\n"
           "transformer-ffn-depth: 2\ntransformer-ffn-activation: relu\ntied-embeddings-all: true\n"
           "dim-vocabs:\n  - {}\n  - {}\n").format(d, vocab, vocab).encode() + b"\0"
    tensors.append(("special:model.yml", 0x101, (len(yml),), yml))
    head = struct.pack("<QQ", 1, len(tensors))
    for name, t, shape, data in tensors:
        head += struct.pack("<QQQQ", len(name) + 1, t, len(shape), len(data))
    for name, t, shape, data in tensors:
        head += name.encode() + b"\0"
    for name, t, shape, data in tensors:
        head += struct.pack("<{}i".format(len(shape)), *shape)
    pad = (256 - (len(head) + 8) % 256) % 256
    head += struct.pack("<Q", pad) + b"\0" * pad
    with open(path, "wb") as f:
        f.write(head + b"".join(data for name, t, shape, data in tensors))
    return want, qa


if np is not None:
    model = os.path.join(WORK, "model.bin")
    want, qa = marian_file(model)
    tr = vc.MarianTranslator(model)
    assert set(tr.W) == set(want), set(want) ^ set(tr.W)
    for name, a in want.items():
        assert np.allclose(tr.W[name].reshape(a.shape), a, atol=1e-6), name
    assert tr.qa == qa and tr.cfg["dim-emb"] == "8" and tr.cfg["dim-vocabs"] == ["12", "12"], (tr.qa, tr.cfg)
    one = tr._batch([[3, 4, 5, 0]])
    assert all(0 < t < 12 for t in one[0]) and len(one[0]) <= 4 * 3 + 10, one
    # a sentence comes out the same alone and beside a longer one (which pads it)
    both = tr._batch([[3, 4, 5, 0], [6, 7, 8, 9, 10, 11, 2, 0]])
    assert both[0] == one[0] and both[1] == tr._batch([[6, 7, 8, 9, 10, 11, 2, 0]])[0], (one, both)
    # the shortlist: the output's words are its common ones and those of the source's words
    sl = os.path.join(WORK, "shortlist.bin")
    off = np.array([0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], np.uint64)  # (word w -> lists[off[w]:off[w + 1]])
    lists = np.array([0, 1, 2, 9, 9, 9, 9, 9, 9, 9, 9, 9], np.uint32)
    with open(sl, "wb") as f:
        f.write(struct.pack("<6Q", 0xF11A48D5013417F5, 0, 2, 2, len(off), len(lists)) + off.tobytes() + lists.tobytes())
    tr = vc.MarianTranslator(model, shortlist=sl)
    out = tr._batch([[3, 4, 5, 0]])[0]
    assert set(out) <= {1, 9}, out  # (0 is the end; 1: common; 9: what 3, 4, 5 translate as)
    try:
        bad = os.path.join(WORK, "bad.bin")
        with open(bad, "wb") as f:
            f.write(struct.pack("<QQ", 2, 0))
        vc.MarianTranslator(bad)
        raise AssertionError("not a Marian model")
    except RuntimeError:
        pass
    # the worker's own pieces: cutting the sound where it is quiet, and words that couldn't be aligned
    audio = np.ones(16000 * 4, np.float32)
    audio[16000 * 2: 16000 * 2 + 4000] = 0.0
    cut = vc._w_quiet_cut(np, audio, 16000, 16000 * 4)
    assert 16000 * 2 <= cut <= 16000 * 2 + 4000, cut
    # Whisper's words moved off the silence it gives them: "a" said from 1.0 s, "b" until 2.5 s
    audio = np.zeros(16000 * 4, np.float32)
    audio[16000:16000 * 5 // 2] = 0.5 * np.sin(np.arange(24000) * 0.3)
    assert vc._w_trim_silence(np, audio, [["a", 10.0, 11.5], ["b", 11.5, 13.0], ["c", 13.6, 13.9]], 10.0) == \
        [["a", 11.0, 11.5], ["b", 11.5, 12.5], ["c", 13.6, 13.9]]  # (c: all silence; kept as it was, 80 ms or more)
    # the sound read from the start of the video's timeline: one that starts 1.5 s after the picture begins with
    # 1.5 s of silence (else every time heard would be 1.5 s early)
    late = os.path.join(WORK, "late.mp4")
    ffmpeg = shutil.which("ffmpeg")
    subprocess.run([ffmpeg, "-v", "error", "-y", "-f", "lavfi", "-i", "color=gray:size=64x48:rate=10:d=4",
                    "-f", "lavfi", "-itsoffset", "1.5", "-i", "sine=frequency=440:duration=2.5", "-map", "0:v",
                    "-map", "1:a", "-c:v", "libx264", "-preset", "ultrafast", "-c:a", "aac", late], check=True)
    sound = vc._w_read_all({"ffmpeg": ffmpeg, "path": late, "stream": 1})
    assert abs(len(sound) / 16000 - 4.0) < 0.1, len(sound) / 16000
    assert np.abs(sound[:16000 * 14 // 10]).max() < 0.01 and np.abs(sound[16000 * 16 // 10:16000 * 2]).max() > 0.1
else:
    print("(numpy isn't installed: the translation model's tests are skipped)")
words = vc._w_words({"chunks": [{"text": "a", "timestamp": (0.5, 1.0)}], "unaligned_words": [{"text": "b"}, "c"]},
                    10.0, 14.0)
assert words == [["a", 10.5, 11.0], ["b", 11.0, 12.5], ["c", 12.5, 14.0]], words


# the graphics card: used only when it has room for the model; out of memory part way, again on the processor


class FakeCuda:
    def __init__(self, free, there=True):
        self.free, self.there = free, there

    def is_available(self):
        return self.there

    def mem_get_info(self):
        if self.free is None:
            raise RuntimeError("no driver")
        return self.free, 6 * 2**30


class FakeTorch:
    def __init__(self, free, there=True):
        self.cuda = FakeCuda(free, there)


weights = os.path.join(WORK, "weights")
os.makedirs(weights)
with open(os.path.join(weights, "model.safetensors"), "wb") as f:
    f.truncate(900 * 2**20)  # (as big as Nano's)
said = []
note = lambda f, text=None: said.append(text)
room = vc.SPEECH_GPU_ROOM["transcribe"]
spec = {"model": weights}
# (which one, and why, is told under what is being done: after a tab)
need = vc.fmt_bytes(int(900 * 2**20 * 1.1) + room)
assert vc._w_device(FakeTorch(5 * 2**30), spec, note, room) == "cuda"
assert said[-1] == "Loading the speech model…\tUsing GPU (reserving {})".format(need), said
assert vc._w_device(FakeTorch(240 * 2**20), spec, note, room) == "cpu"  # (the card of the error: 240 MB free)
assert said[-1] == "Loading the speech model…\tUsing CPU (for GPU {} is needed but only 240.0 MB is available)" \
    .format(need), said
assert vc._w_with_note(spec, "Transcribing…") == "Transcribing…\t" + said[-1].split("\t")[1]
assert vc._w_device(FakeTorch(int(900 * 2**20 * 1.1) + room + 1), spec, note, room) == "cuda"
assert vc._w_device(FakeTorch(int(900 * 2**20 * 1.1) + room - 1), spec, note, room) == "cpu"
assert vc._w_device(FakeTorch(5 * 2**30), dict(spec, device="cpu"), note, room) == "cpu"
assert vc._w_device(FakeTorch(5 * 2**30, there=False), spec, note, room) == "cpu"
assert said[-1].endswith("\tUsing CPU (no NVIDIA GPU)"), said[-1]
assert vc._w_device(FakeTorch(None), spec, note, room) == "cpu"  # (its memory can't be read)
assert said[-1].endswith("\tUsing CPU (the GPU's free memory can't be read)"), said[-1]
# Whisper's room: its weights and the room fit the 2.7 GB the card of the question had free
assert int(vc.TRANSCRIBE_MODEL_BYTES["whisper"] * 1.1) + vc.SPEECH_GPU_ROOM["whisper"] < 2.6 * 2**30


class OutOfMemoryError(RuntimeError):
    pass


tried = []


def task(spec, progress):
    tried.append(spec.get("device"))
    if spec.get("device") != "cpu":
        raise OutOfMemoryError("CUDA out of memory. Tried to allocate 532.00 MiB.")
    return {"words": []}


said[:] = []
assert vc._w_run(task, {"model": weights}, note) == {"words": []} and tried == [None, "cpu"], tried
assert said == ["Starting again…\tUsing CPU (the GPU ran out of memory)"], said
tried[:] = []


def fails(error):
    def task(spec, progress):
        tried.append(spec.get("device"))
        raise error
    return task


for error, spec in ((OutOfMemoryError("CUDA out of memory"), {"device": "cpu"}),  # (on the processor already)
                    (ValueError("bad"), {})):  # (another error)
    tried[:] = []
    try:
        vc._w_run(fails(error), spec, note)
        raise AssertionError("the error stands")
    except type(error):
        assert len(tried) == 1, tried
assert vc._w_out_of_memory(RuntimeError("CUDA out of memory. Tried to allocate 2 GiB")) and \
    not vc._w_out_of_memory(RuntimeError("other"))

# a worker dies with the app, even when the app is killed (so none is left holding the graphics card's memory)
child = "import os, signal, time\n{}\ndie_with_parent()\ntime.sleep(60)\n".format(inspect.getsource(vc.die_with_parent))
app = subprocess.Popen([sys.executable, "-c", "import subprocess, sys, time\n"
                        "p = subprocess.Popen([sys.executable, '-c', sys.argv[1]])\n"
                        "print(p.pid, flush=True)\ntime.sleep(60)", child], stdout=subprocess.PIPE, text=True)
worker = int(app.stdout.readline())
time.sleep(0.5)
app.kill()
app.wait()


def gone(pid):
    try:
        with open("/proc/{}/status".format(pid)) as f:
            return "\nState:\tZ" in f.read()  # (dead, not yet reaped)
    except OSError:
        return True
for _ in range(50):
    if gone(worker):
        break
    time.sleep(0.1)
assert gone(worker), "the worker outlived the app"

# ----- the real thing, with the speech tools installed (VC_TEST_SPEECH: their folder)

LIVE = os.environ.get("VC_TEST_SPEECH")
if LIVE:
    os.environ["VIDCOMBINE_AI_DIR"] = os.path.abspath(LIVE)
    caps = vc.Caps()
    caps.check(vc.Job())
    job = vc.Job()
    vc.setup_speech(job, ["transcribe", "speakers", "translate"], "nano", [("en", "fr")])
    # two people talking (sherpa-onnx's test recording), with a picture
    wav = vc.speech_dir("test-media", "two-speakers-en.wav")
    if not os.path.exists(wav):
        os.makedirs(os.path.dirname(wav), exist_ok=True)
        vc.download(vc._SHERPA + "speaker-segmentation-models/3-two-speakers-en.wav", wav, job)
    talk = os.path.join(WORK, "talk.mp4")
    subprocess.run([caps.ffmpeg, "-v", "error", "-y", "-f", "lavfi", "-i", "color=gray:size=160x120:rate=10",
                    "-i", wav, "-shortest", "-c:v", "libx264", "-preset", "ultrafast", "-c:a", "aac", talk], check=True)
    c = vc.Clip(talk)
    c.apply_probe(vc.probe_file(caps, talk, job))
    shown = []
    made = vc.run_speech_request(job, c, caps, {"kind": "transcribe", "model": "nano", "language": None,
                                                "mode": "verbatim", "speakers": 2, "translate": "fr"},
                                 lambda f, text: shown.append((f, text)))
    assert [(e[1], e[3], r) for e, r in made] == [("eng", False, None), ("fra", True, None)], made
    assert shown[-1][0] > 0.99 and all(0 <= f <= 1.0001 for f, t in shown), shown[-5:]
    en, fr = vc.read_srt(made[0][0][0]), vc.read_srt(made[1][0][0])
    text = " ".join(t for s, e, t in en)
    assert "generative AI" in text and "Speaker 1:" in text and "Speaker 2:" in text, text
    assert near(en[0][0], 0.5, 0.3) and en[-1][1] <= c.duration + 0.5, (en[0], en[-1])
    assert "générative" in " ".join(t for s, e, t in fr), fr
    assert all(len(l) <= 42 for s, e, t in en for l in t.split("\n")), en
    # the transcript is kept: asked again, it isn't made again
    kept = sorted(os.listdir(vc.session_dir("transcripts")))
    made2 = vc.run_speech_request(job, c, caps, {"kind": "transcribe", "model": "nano", "language": None,
                                                 "mode": "verbatim", "speakers": 0}, lambda f, t: None)
    assert sorted(os.listdir(vc.session_dir("transcripts"))) == kept
    assert "Speaker" not in open(made2[0][0][0]).read()
    # late subtitles put right: each back to when it is said; their text as it was
    late = os.path.join(WORK, "late.en.srt")
    plain = [(s + 3.0, e + 3.0, t.split(": ", 1)[-1]) for s, e, t in en]
    vc.write_srt(late, plain)
    made = vc.run_speech_request(job, c, caps, {"kind": "retime", "source": late, "lang": "eng", "model": "nano",
                                                "title": "Mine", "default": True}, lambda f, t: None)
    (path, lang, title, default), replaces = made[0]
    assert (lang, title, default, replaces) == ("eng", "Mine", True, late), made
    back = vc.read_srt(path)
    assert [t for s, e, t in back] == [t for s, e, t in plain], back
    assert all(near(a[0], b[0], 0.3) for a, b in zip(back, en)), list(zip(back, en))[:3]
    # a script (text, a word in it not what was heard) timed to the speech
    script = os.path.join(WORK, "script.txt")
    with open(script, "w") as f:
        f.write("\n\n".join(t.replace("\n", " ") for s, e, t in plain).replace("Sanjay", "Sanjeev"))
    made = vc.run_speech_request(job, c, caps, {"kind": "transcribe", "model": "nano", "language": None,
                                                "mode": "verbatim", "speakers": 0, "script": script},
                                 lambda f, t: None)
    timed = vc.read_srt(made[0][0][0])
    assert "Sanjeev" in timed[0][2] and near(timed[0][0], en[0][0], 0.3), timed[:2]
    # someone else's subtitles translated: their times kept
    mine = os.path.join(WORK, "mine.srt")
    vc.write_srt(mine, plain)
    made = vc.run_speech_request(job, c, caps, {"kind": "translate", "source": mine, "lang": "eng", "to": "fr"},
                                 lambda f, t: None)
    tr = vc.read_srt(made[0][0][0])
    ms = lambda cues: {(round(s, 3), round(e, 3)) for s, e, t in cues}
    assert ms(tr) <= ms(plain) and len(tr) >= len(plain) - 2, (tr, plain)
    # Whisper, when it is downloaded: told which language, or telling it; each word timed
    if vc.transcribe_model_ready("whisper"):
        made = vc.run_speech_request(job, c, caps, {"kind": "transcribe", "model": "whisper", "language": None,
                                                    "mode": "verbatim", "speakers": 0}, lambda f, t: None)
        (path, lang, title, default), r = made[0]
        heard = vc.read_srt(path)
        assert lang == "eng" and "generative AI" in " ".join(t for s, e, t in heard), (lang, heard)
        assert near(heard[0][0], en[0][0], 0.5) and heard[-1][1] <= c.duration + 0.5, (heard[0], heard[-1])
        print("speech (Whisper): OK")
    print("speech (with the speech tools): OK")
else:
    print("(VC_TEST_SPEECH isn't set: the speech tools themselves aren't tested)")

shutil.rmtree(WORK)
vc.remove_session_dir()  # (what was made, in RAM: as the app does when it closes)
print("speech: OK")
