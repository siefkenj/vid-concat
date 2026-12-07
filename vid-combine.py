#!/bin/sh
# Vid Combine: join video clips and still images into one video with ffmpeg.
#
#   vid-combine.py [FILES or FOLDERS...]   open the window (files are optional)
#   vid-combine.py --help                  all options
#
# To use it from Nautilus, symlink it into ~/.local/share/nautilus/scripts/.
#
# This file is both a shell script and a Python program. /bin/sh runs the block
# below, which finds a working Python 3.8+ and reports problems in a dialog (when
# started from Nautilus there is no terminal to print to). Python sees the same
# block as the module docstring and skips it.
""":"
APP="Vid Combine"

show_error() {
    printf '%s: %s\n' "$APP" "$1" >&2
    [ -n "$VIDCOMBINE_NO_DIALOGS" ] && return  # tests and scripts: the terminal only
    if command -v zenity >/dev/null 2>&1; then
        zenity --error --no-markup --title="$APP" --width=480 --text="$1" 2>/dev/null
        [ $? -le 1 ] && return
    fi
    if command -v kdialog >/dev/null 2>&1; then
        kdialog --title "$APP" --error "$1" 2>/dev/null && return
    fi
    if command -v notify-send >/dev/null 2>&1; then
        notify-send -u critical "$APP" "$1" 2>/dev/null && return
    fi
    if command -v xmessage >/dev/null 2>&1; then
        xmessage -center "$APP: $1" 2>/dev/null
    fi
}

tried=""
for py in "$VIDCOMBINE_PYTHON" python3 python3.14 python3.13 python3.12 python3.11 python3.10 python3.9 python3.8 python; do
    [ -n "$py" ] && command -v "$py" >/dev/null 2>&1 || continue
    if err=$("$py" -c 'import sys; sys.exit(sys.version_info < (3, 8))' 2>&1); then
        exec "$py" "$0" "$@"
    fi
    tried="$tried
  $(command -v "$py"): ${err:-too old (Python 3.8 or newer is needed)}"
done
if [ -n "$tried" ]; then
    show_error "No working Python 3.8 or newer was found. Tried:$tried"
else
    show_error "Python 3 is not installed (or not on PATH), so Vid Combine can't start. Install python3 and try again."
fi
exit 1
":"""

import os
import re
import sys
import json
import math
import time
import heapq
import bisect
import shlex
import shutil
import signal
import hashlib
import unicodedata
import tempfile
import itertools
import threading
import traceback
import subprocess
import collections
from collections import deque
from fractions import Fraction

APP_NAME = "Vid Combine"
APP_ID = "io.github.vidcombine.CombineVideos"
VERSION = "2.5"  # a minor bump for every change
TITLE = "{} ({})".format(APP_NAME, VERSION)  # the main window's title
# nothing is kept here any more (everything temporary is in RAM, see session_dir, and messages go to the
# console); earlier versions left a log and temporary files, which are removed at start-up
OLD_CACHE_DIR = os.path.join(os.environ.get("XDG_CACHE_HOME") or os.path.expanduser("~/.cache"), "vid-combine")
OUTPUT_EXTS = (".mkv", ".mp4", ".mov", ".m4v", ".webm")
MEDIA_EXTS = {
    ".mp4", ".m4v", ".mov", ".mkv", ".webm", ".avi", ".wmv", ".flv", ".mpg", ".mpeg", ".mts",
    ".m2ts", ".ts", ".3gp", ".ogv", ".vob", ".mxf", ".dv",
    ".jpg", ".jpeg", ".png", ".webp", ".bmp", ".gif", ".tif", ".tiff", ".heic", ".avif",
}
IMAGE_EXTS = {".jpg", ".jpeg", ".png", ".webp", ".bmp", ".gif", ".tif", ".tiff", ".heic", ".avif"}
MIN_CROP = 16
MAX_FRAME_SIDE = 8192  # largest still frame we pull into memory for the crop editor
DND_PREFIX = "vidcombine-clip:"


# ============================================================================
# Safety layer: messages and error reporting that work without GTK
# ============================================================================

_log_lock = threading.Lock()


def log(*parts):
    """ a message on the console (stderr); nothing is saved. Never raises. """
    try:
        msg = " ".join(str(p) for p in parts)
        with _log_lock:
            sys.stderr.write(time.strftime("%H:%M:%S ") + msg + "\n")
            sys.stderr.flush()
    except Exception:
        pass


def distro_ids():
    try:
        with open("/etc/os-release") as f:
            info = dict(line.rstrip("\n").split("=", 1) for line in f if "=" in line)
        return (info.get("ID", "") + " " + info.get("ID_LIKE", "")).replace('"', "").split()
    except Exception:
        return []


INSTALL_HINTS = {
    "gtk": [
        ("gentoo", "emerge --ask dev-python/pygobject gui-libs/gtk gui-libs/libadwaita"),
        ("debian", "sudo apt install python3-gi gir1.2-gtk-4.0 gir1.2-adw-1"),
        ("fedora", "sudo dnf install python3-gobject gtk4 libadwaita"),
        ("arch", "sudo pacman -S python-gobject gtk4 libadwaita"),
    ],
    "ffmpeg": [
        ("gentoo", 'emerge --ask media-video/ffmpeg   (with USE="x264 vidstab")'),
        ("debian", "sudo apt install ffmpeg"),
        ("fedora", "sudo dnf install ffmpeg   (from RPM Fusion)"),
        ("arch", "sudo pacman -S ffmpeg"),
    ],
    "vidstab": [
        ("gentoo", 'enable the "vidstab" USE flag for media-video/ffmpeg:\n'
                   '  echo "media-video/ffmpeg vidstab" >> /etc/portage/package.use/ffmpeg\n'
                   '  emerge --ask --oneshot media-video/ffmpeg'),
        ("debian", "the standard ffmpeg package includes vid.stab: sudo apt install ffmpeg"),
        ("fedora", "install ffmpeg from RPM Fusion (built with vid.stab)"),
        ("arch", "the standard ffmpeg package includes vid.stab"),
    ],
    "media": [
        ("gentoo", 'enable the "gstreamer" USE flag for gui-libs/gtk and\n'
                   '  emerge --ask media-plugins/gst-plugins-meta media-plugins/gst-plugins-libav'),
        ("debian", "sudo apt install libgtk-4-media-gstreamer gstreamer1.0-plugins-good gstreamer1.0-libav"),
        ("fedora", "sudo dnf install gstreamer1-plugins-good gstreamer1-plugin-libav"),
        ("arch", "sudo pacman -S gst-plugins-good gst-libav"),
    ],
}


def install_hint(what):
    hints = INSTALL_HINTS[what]
    ids = distro_ids()
    for distro, hint in hints:
        if distro in ids or (distro == "debian" and "ubuntu" in ids):
            return "To fix this, install it:\n  " + hint
    return "To fix this, install it, e.g.\n" + "\n".join("  {}: {}".format(d, h) for d, h in hints)


def fallback_dialog(title, text, details=None, kind="error"):
    """ show a message without GTK: zenity, kdialog, notify-send or xmessage """
    full = text + ("\n\n" + details if details else "")
    log(kind.upper(), title, "|", full)
    if os.environ.get("VIDCOMBINE_NO_DIALOGS"):
        return
    short = full if len(full) < 3000 else full[:3000] + "\n…"
    attempts = []
    zenity = shutil.which("zenity")
    if zenity:
        flag = {"error": "--error", "warning": "--warning"}.get(kind, "--info")
        attempts.append(([zenity, flag, "--no-markup", "--title", title, "--width", "520", "--text", short], (0, 1, 5)))
    kdialog = shutil.which("kdialog")
    if kdialog:
        flag = {"error": "--error", "warning": "--sorry"}.get(kind, "--msgbox")
        attempts.append(([kdialog, "--title", title, flag, short], (0, 1)))
    notify = shutil.which("notify-send")
    if notify:
        attempts.append(([notify, "-u", "critical" if kind == "error" else "normal", title, short[:500]], (0,)))
    xmessage = shutil.which("xmessage")
    if xmessage:
        attempts.append(([xmessage, "-center", title + "\n\n" + short], (0, 101)))
    for cmd, ok_codes in attempts:
        try:
            r = subprocess.run(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        except OSError:
            continue
        if r.returncode in ok_codes:
            return


_gui_error_handler = None  # set once the GTK main loop is running


def report_exception(exc_type, exc, tb, context=None):
    """ last-resort handler for unexpected exceptions, from any thread """
    if exc_type is not None and issubclass(exc_type, KeyboardInterrupt):
        return
    text = "".join(traceback.format_exception(exc_type, exc, tb))
    log("EXCEPTION", context or "", "\n" + text)
    summary = "{}: {}".format(exc_type.__name__ if exc_type else "Error", exc)
    if _gui_error_handler is not None:
        _gui_error_handler(summary, text)
    else:
        fallback_dialog(APP_NAME, "Something went wrong:\n" + summary, text)


sys.excepthook = report_exception
threading.excepthook = lambda a: report_exception(a.exc_type, a.exc_value, a.exc_traceback,
                                                  "thread " + str(a.thread.name if a.thread else ""))


# ============================================================================
# Core: running ffmpeg, probing, building the filter graph (no GTK in here)
# ============================================================================

class Cancelled(Exception):
    pass


class UserError(Exception):
    """ an error whose message is meant for the user (no traceback needed) """
    def __init__(self, message, details=None):
        super().__init__(message)
        self.details = details


_children = set()
_children_lock = threading.Lock()
_shutting_down = threading.Event()  # once set, no new processes or temporary files
NICE = shutil.which("nice")


def spawn(cmd, background=False, **kw):
    """ start a process; background work runs at lower CPU priority """
    if _shutting_down.is_set():
        raise Cancelled()
    if background and NICE:
        cmd = [NICE, "-n", "10"] + list(cmd)
    try:
        p = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, **kw)
    except FileNotFoundError:
        name = os.path.basename(cmd[0])
        raise UserError("{} was not found.".format(name), install_hint("ffmpeg"))
    except OSError as e:
        raise UserError("Could not run {}: {}".format(cmd[0], e.strerror or e))
    with _children_lock:
        _children.add(p)
        late = _shutting_down.is_set()  # shutdown began while it was starting
    if late:
        _kill(p)
        raise Cancelled()
    return p


def _forget(p):
    with _children_lock:
        _children.discard(p)


def _kill(p):
    try:
        p.kill()
    except Exception:
        pass


def kill_all_children():
    """ for shutdown: stop every process we started, and start no more """
    with _children_lock:
        _shutting_down.set()
        procs = list(_children)
    for p in procs:
        _kill(p)


def ffmpeg_summary(stderr):
    """ the useful part of ffmpeg's error output, in a sentence or two """
    lines = [l.strip() for l in stderr.splitlines() if l.strip() and not l.startswith("frame=")]
    if not lines:
        return ""
    text = "\n".join(lines[-3:])
    if "Invalid data found when processing input" in text:
        return "ffmpeg can't read this file (it is not a video or image it understands)."
    if "No such file or directory" in text:
        return "File not found."
    if "Permission denied" in text:
        return "Permission denied."
    if "No space left on device" in text:
        return "The disk is full."
    return text


class Job:
    """ a unit of background work; cancelling it kills its processes """
    def __init__(self, fn=None, priority=5, name=""):
        self.fn, self.priority, self.name = fn, priority, name
        self.cancelled = False
        self._procs = []
        self._lock = threading.Lock()

    def cancel(self):
        self.cancelled = True
        with self._lock:
            procs = list(self._procs)
        for p in procs:
            _kill(p)

    def check(self):
        if self.cancelled:
            raise Cancelled()

    def popen(self, cmd, background=False, **kw):
        self.check()
        p = spawn(cmd, background, **kw)
        with self._lock:
            self._procs.append(p)
        if self.cancelled:
            _kill(p)
        return p

    def _release(self, p):
        with self._lock:
            if p in self._procs:
                self._procs.remove(p)
        _forget(p)

    def run(self, cmd, timeout=None, background=False):
        """ run cmd and return (stdout bytes, stderr text); raise UserError on failure """
        p = self.popen(cmd, background, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        try:
            out, err = p.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            _kill(p)
            p.communicate()
            raise UserError("{} took longer than {} s and was stopped.".format(os.path.basename(cmd[0]), timeout))
        finally:
            self._release(p)
        self.check()
        err = err.decode("utf-8", "replace")
        if p.returncode != 0:
            raise UserError(ffmpeg_summary(err) or "{} failed (exit code {}).".format(os.path.basename(cmd[0]), p.returncode),
                            err[-6000:] + "\n\n$ " + shlex.join(cmd))
        return out, err

    def run_progress(self, cmd, total_secs, on_progress, background=False):
        """ run an ffmpeg command that has `-progress pipe:1`, reporting a 0..1 fraction """
        p = self.popen(cmd, background, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                       universal_newlines=True, errors="replace", bufsize=1)
        err_lines = deque(maxlen=300)
        reader = threading.Thread(target=lambda: err_lines.extend(l.rstrip("\n") for l in p.stderr),
                                  daemon=True, name="stderr")
        reader.start()
        try:
            for line in p.stdout:
                key, _, value = line.strip().partition("=")
                if key in ("out_time_us", "out_time_ms") and total_secs > 0:
                    try:
                        on_progress(min(1.0, max(0.0, int(value) / 1e6 / total_secs)))
                    except ValueError:
                        pass
            p.wait()
        finally:
            self._release(p)
        reader.join(5)
        self.check()
        err = "\n".join(err_lines)
        if err:
            log("ffmpeg output:\n" + err[-4000:])
        if p.returncode != 0:
            raise UserError(ffmpeg_summary(err) or "ffmpeg failed (exit code {}).".format(p.returncode),
                            err[-8000:] + "\n\n$ " + shlex.join(cmd))
        on_progress(1.0)


class JobQueue:
    """ worker threads pulling jobs from a priority queue (lower number runs first) """
    def __init__(self, name, workers):
        self._heap = []
        self._cv = threading.Condition()
        self._seq = itertools.count()
        for i in range(workers):
            threading.Thread(target=self._loop, daemon=True, name="{}-{}".format(name, i)).start()

    def submit(self, fn, priority=5, name=""):
        job = Job(fn, priority, name)
        with self._cv:
            heapq.heappush(self._heap, (priority, next(self._seq), job))
            self._cv.notify()
        return job

    def _loop(self):
        while True:
            with self._cv:
                while not self._heap:
                    self._cv.wait()
                job = heapq.heappop(self._heap)[2]
            if job.cancelled or _shutting_down.is_set():
                continue
            try:
                job.fn(job)
            except Cancelled:
                pass
            except Exception:
                report_exception(*sys.exc_info(), context=job.name)


class LatestOnly:
    """ a single worker thread that only ever runs the most recently requested task """
    def __init__(self, name):
        self._cv = threading.Condition()
        self._task = None
        self._stopped = False
        threading.Thread(target=self._loop, daemon=True, name=name).start()

    def request(self, fn):
        with self._cv:
            self._task = fn
            self._cv.notify()

    def stop(self):
        with self._cv:
            self._stopped = True
            self._task = None
            self._cv.notify()

    def _loop(self):
        while True:
            with self._cv:
                while self._task is None and not self._stopped:
                    self._cv.wait()
                if self._stopped:
                    return
                fn, self._task = self._task, None
            try:
                fn()
            except Cancelled:
                pass
            except Exception:
                report_exception(*sys.exc_info(), context="frame fetch")


# ---------------------------------------------------------------- numbers & formatting

STANDARD_FPS = [Fraction(24000, 1001), Fraction(24), Fraction(25), Fraction(30000, 1001), Fraction(30),
                Fraction(48), Fraction(50), Fraction(60000, 1001), Fraction(60), Fraction(90),
                Fraction(100), Fraction(120), Fraction(240)]


def snap_fps(fps):
    """ phones record at e.g. 29.87 fps; use the standard rate it was meant to be """
    best = min(STANDARD_FPS, key=lambda s: abs(s - fps))
    return best if abs(best - fps) / fps < 0.02 else fps


def parse_fps(text):
    try:
        fps = Fraction(text.strip())
    except (ValueError, ZeroDivisionError):
        return None
    if not 0 < fps <= 1000:
        return None
    for s in STANDARD_FPS:
        if abs(s - fps) < Fraction(1, 200):
            return s
    return fps.limit_denominator(1001)


def fps_label(fps):
    return "{:.3f}".format(float(fps)).rstrip("0").rstrip(".")


def secs(x):
    """ a number of seconds formatted for ffmpeg """
    return "{:.6f}".format(x).rstrip("0").rstrip(".")


def fmt_time(t, precise=True):
    t = max(0.0, t or 0.0)
    # round once, up front, so 59.996 s becomes 1:00.00 rather than 0:60.00
    whole, cs = divmod(int(round(t * 100)), 100) if precise else (int(t), 0)
    h, rest = divmod(whole, 3600)
    m, s = divmod(rest, 60)
    sec = "{:02d}.{:02d}".format(s, cs) if precise else "{:02d}".format(s)
    return "{}:{:02d}:{}".format(h, m, sec) if h else "{}:{}".format(m, sec)


def fmt_secs_short(t, words=False):
    """ a length in few characters: 0.4s, 12s, 3m, 1h (words: 0.4 s, 12.3 s, 3:05 min) """
    t = max(0.0, t)
    if words:
        return "{:.1f} s".format(t) if t < 60 else "{} min".format(fmt_time(t, False))
    if t < 9.95:
        return "{:.1f}s".format(t)
    if t < 59.5:
        return "{:.0f}s".format(t)
    return "{:.0f}m".format(t / 60) if t < 3570 else "{:.0f}h".format(t / 3600)


def aspect_text(w, h):
    """ "16:9", "4:3"… for the usual shapes, otherwise like "1.91:1" """
    if w <= 0 or h <= 0:
        return "?"
    r = w / h
    for a, b in ((16, 9), (4, 3), (1, 1), (3, 2), (5, 4), (21, 9), (2, 1)):
        for x, y in ((a, b), (b, a)):
            if abs(r - x / y) / (x / y) < 0.01:
                return "{}:{}".format(x, y)
    return "{:.2f}:1".format(r) if r >= 1 else "1:{:.2f}".format(1 / r)


def round_up_even(n):
    """ round up to the next even number (libx264 with yuv420p needs even sizes) """
    n = int(round(n))
    return n + n % 2


def get_optimal_size(sizes):
    """ takes in an array of tuples (width,height)
    and outputs the (width,height) pair closest to the average """
    ave_w = sum(w for w, h in sizes) / len(sizes)
    ave_h = sum(h for w, h in sizes) / len(sizes)
    return min(sizes, key=lambda s: math.sqrt((s[0] - ave_w)**2 + (s[1] - ave_h)**2))


def safe_stem(text, fallback="combined"):
    """ a plain file name part: only ASCII letters, digits, single spaces, '.', '_' and '-', never starting
    with '-' (an option) or '.' (a hidden file), nor starting or ending with a space """
    text = unicodedata.normalize("NFKD", text).encode("ascii", "ignore").decode("ascii")
    text = re.sub(r"[^A-Za-z0-9._\s-]+", "_", text)
    text = re.sub(r"\s*_+\s+|\s+_+\s*", " ", text)    # "a [b]" -> "a b", not "a _b_"
    text = re.sub(r"\s+", " ", text)
    text = re.sub(r"([._-])[._-]+", r"\1", text).strip(" ._-")
    return text[:80].rstrip(" ._-") or fallback


def short_dir(path, limit=60):
    """ a folder as people read it: "~" for the home folder, and the middle left out of a long path
    ("~/…/Trips/2024") """
    home = os.path.expanduser("~").rstrip(os.sep)
    if home and (path == home or path.startswith(home + os.sep)):
        path = "~" + path[len(home):]
    if len(path) <= limit:
        return path
    parts = path.split(os.sep)
    head, rest = (os.sep + parts[1], parts[2:]) if parts[0] == "" else (parts[0], parts[1:])
    tail = [rest.pop()]
    while rest and len(head) + len(os.sep.join([""] + rest[-1:] + tail)) + 3 <= limit:
        tail.insert(0, rest.pop())
    return os.sep.join([head, "…"] + tail) if rest else os.sep.join([head] + tail)


def folder_button(on_click):
    """ the "./" or ".../" in front of a save name: it shows where the file goes and chooses the folder """
    btn = Gtk.Button(label="./", valign=Gtk.Align.CENTER)
    btn.add_css_class("folder-prefix")
    btn.connect("clicked", lambda *_: on_click())
    return btn


def show_folder(btn, folder, here):
    """ "./" when the file is saved next to the videos it was made from (`here`), ".../" otherwise """
    same = bool(folder) and here is not None and os.path.abspath(folder) == os.path.abspath(here)
    btn.set_label("./" if same else ".../")
    btn.set_tooltip_text("Saved in {}{}\nClick to choose another folder".format(
        short_dir(folder) if folder else "…", " (the same folder as the videos)" if same else ""))


def natural_key(path):
    return [int(t) if t.isdigit() else t.lower() for t in re.split(r"(\d+)", path)]


def ff_quote(value):
    """ escape a string used as a filter option value inside a filtergraph """
    v = str(value)
    for ch in "\\':":           # level 1: the option value
        v = v.replace(ch, "\\" + ch)
    for ch in "\\'[],;":        # level 2: the filtergraph
        v = v.replace(ch, "\\" + ch)
    return v


# ---------------------------------------------------------------- tools & capabilities

class Caps:
    """ what the installed ffmpeg can do """
    def __init__(self):
        self.ffmpeg = os.environ.get("VIDCOMBINE_FFMPEG") or shutil.which("ffmpeg")
        self.ffprobe = os.environ.get("VIDCOMBINE_FFPROBE") or shutil.which("ffprobe")
        self.checked = False
        self.ok = False
        self.version = ""
        self.encoders = set()
        self.filters = set()
        self.pix_fmts = {}  # encoder -> the pixel formats it takes (only for the encoders that can keep HDR)
        self.problems = []  # (kind, message, details)

    @property
    def can_tonemap(self):
        """ whether HDR can be turned into SDR. The filters are built into every ffmpeg unless it was
        built without them, so this is assumed until ffmpeg has been asked (pictures can be wanted sooner). """
        return not self.checked or {"lut3d", "setparams"} <= self.filters

    def hdr_encoder(self, ext):
        """ the encoder that can keep HDR (10 bits a sample) in a file of this type, or None """
        for enc in HDR_ENCODERS[".webm" if ext == ".webm" else ""]:
            if HDR_PIX_FMT in self.pix_fmts.get(enc, ()):
                return enc
        return None

    @property
    def stab_method(self):
        if {"vidstabdetect", "vidstabtransform"} <= self.filters:
            return "vidstab"
        if "deshake" in self.filters:
            return "deshake"
        return None

    @property
    def h264_encoder(self):
        for enc in ("libx264", "libopenh264", "mpeg4"):
            if enc in self.encoders:
                return enc
        return None

    def check(self, job):
        """ run the tools once to make sure they work; fills in self.problems """
        for name in ("ffmpeg", "ffprobe"):
            path = getattr(self, name)
            if not path or not os.access(path, os.X_OK):
                where = " (looked for {})".format(path) if path else ""
                self.problems.append(("error", "{} is not installed{}, so videos can't be read or combined."
                                      .format(name, where), install_hint("ffmpeg")))
                continue
            try:
                out, _ = job.run([path, "-hide_banner", "-version"], timeout=20)
                if name == "ffmpeg":
                    self.version = out.decode("utf-8", "replace").split("\n")[0]
            except UserError as e:
                self.problems.append(("error", "{} is installed ({}) but doesn't work: {}".format(name, path, e),
                                      (e.details or "") + "\n\n" + install_hint("ffmpeg")))
        if self.ffmpeg and not self.problems:
            try:
                out, _ = job.run([self.ffmpeg, "-hide_banner", "-encoders"], timeout=20)
                self.encoders = set(re.findall(r"^\s*[VAS][\w.]{5}\s+(\S+)", out.decode("utf-8", "replace"), re.M))
                out, _ = job.run([self.ffmpeg, "-hide_banner", "-filters"], timeout=20)
                self.filters = set(re.findall(r"^\s*[\w.|]{2,3}\s+(\w+)\s+\S+->\S+", out.decode("utf-8", "replace"), re.M))
                for enc in {e for encs in HDR_ENCODERS.values() for e in encs} & self.encoders:
                    out, _ = job.run([self.ffmpeg, "-hide_banner", "-h", "encoder=" + enc], timeout=20)
                    m = re.search(r"Supported pixel formats:(.*)", out.decode("utf-8", "replace"))
                    self.pix_fmts[enc] = set(m.group(1).split()) if m else set()
            except UserError as e:
                self.problems.append(("error", "Couldn't ask ffmpeg what it supports: {}".format(e), e.details))
        if self.ffmpeg and not self.problems:
            if not self.h264_encoder:
                self.problems.append(("error", "This ffmpeg has no usable video encoder (libx264, libopenh264 or mpeg4).",
                                      install_hint("ffmpeg")))
            elif self.h264_encoder != "libx264":
                self.problems.append(("warning", "This ffmpeg has no libx264, so {} is used (bigger files or lower quality)."
                                      .format(self.h264_encoder), install_hint("ffmpeg")))
            if "aac" not in self.encoders:
                self.problems.append(("error", "This ffmpeg has no AAC audio encoder.", install_hint("ffmpeg")))
        self.ok = bool(self.ffmpeg and self.ffprobe) and not any(k == "error" for k, _, _ in self.problems)
        self.checked = True

    def describe(self):
        stab = {"vidstab": "vid.stab (two-pass, like OpenShot)", "deshake": "deshake only (vid.stab missing)"}
        lines = ["ffmpeg: " + (self.ffmpeg or "not found"),
                 "ffprobe: " + (self.ffprobe or "not found"),
                 "version: " + (self.version or "unknown"),
                 "video encoder: " + (self.h264_encoder or "none"),
                 "webm encoder: " + ("libvpx-vp9" if "libvpx-vp9" in self.encoders else "none"),
                 "stabilization: " + stab.get(self.stab_method, "not available"),
                 "HDR to SDR: " + ("lut3d" if self.can_tonemap else "not available (no lut3d filter)"),
                 "keeping HDR: " + (", ".join("{} ({})".format(ENCODER_NAMES[e], e) for e in filter(
                     None, (self.hdr_encoder(".mkv"), self.hdr_encoder(".webm")))) or "not available (no 10-bit encoder)")]
        return "\n".join(lines)


# ---------------------------------------------------------------- probing

def get_streams(lst):
    """ return the first real video stream and the first audio stream in the file """
    video, audio = {}, {}
    for s in lst:
        # cover art (common in mkv files) is listed as a video stream; skip it
        if not video and s.get('codec_type') == 'video' \
                and not s.get('disposition', {}).get('attached_pic'):
            video = s
        if not audio and s.get('codec_type') == 'audio':
            audio = s
    return video, audio


def get_rotation(vid_info):
    """ rotation in degrees; old ffprobe puts it in tags, new ffprobe in side data """
    rotate = vid_info.get('tags', {}).get('rotate')
    if rotate is None:
        for side_data in vid_info.get('side_data_list', []):
            if 'rotation' in side_data:
                rotate = side_data['rotation']
                break
    try:
        return int(float(rotate or 0))
    except ValueError:
        return 0


def get_fps(vid_info):
    """ frame rate of the stream, or None if ffprobe doesn't know it """
    for key in ('avg_frame_rate', 'r_frame_rate'):
        try:
            fps = Fraction(vid_info.get(key, '0/1'))
        except (ValueError, ZeroDivisionError):
            # ffprobe reports an unknown rate as "0/0"
            continue
        if fps > 0:
            return fps
    return None


# ---------------------------------------------------------------- HDR

HDR_TRANSFERS = {"smpte2084": "PQ", "arib-std-b67": "HLG"}  # ffprobe's color_transfer -> the HDR kind
HDR_PIX_FMT = "yuv420p10le"
# the encoders that can keep HDR, best first: HEVC is what HDR players and TVs expect; 10-bit H.264 plays
# in mpv and VLC but rarely on TVs or in browsers
HDR_ENCODERS = {"": ("libx265", "libx264"), ".webm": ("libvpx-vp9",)}
ENCODER_NAMES = {"libx265": "HEVC", "libx264": "H.264", "libvpx-vp9": "VP9"}
# the order x265's master-display wants: G(x,y)B(x,y)R(x,y)WP(x,y)L(max,min)
MASTERING_KEYS = ("green_x", "green_y", "blue_x", "blue_y", "red_x", "red_y", "white_point_x", "white_point_y",
                  "max_luminance", "min_luminance")
HDR_MATRICES = {"bt2020nc", "bt2020c", "bt709"}
# linear RGB from these primaries to BT.709's (SDR's); HDR is nearly always BT.2020
TO_BT709 = {"bt2020": ((1.6605, -0.5876, -0.0728), (-0.1246, 1.1329, -0.0083), (-0.0182, -0.1006, 1.1187)),
            "smpte432": ((1.2249, -0.2247, 0.0), (-0.0420, 1.0419, 0.0), (-0.0197, -0.0786, 1.0979)),
            "bt709": ((1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0))}
LUT_SIZE = 33  # points a side: as close to a 65-point LUT as makes no visible difference, and quick to make


def color_info(video):
    """ the colour facts of a video stream: whether it is HDR (PQ or HLG; None for SDR), and what an HDR
    stream needs for converting it to SDR or keeping it: its primaries, matrix and range, and its
    mastering display and light level (MaxCLL, MaxFALL) when the file records them """
    transfer = video.get('color_transfer') or ""
    info = {'hdr': HDR_TRANSFERS.get(transfer), 'transfer': transfer,
            'primaries': video.get('color_primaries') or "", 'matrix': video.get('color_space') or "",
            'range': video.get('color_range') or "", 'mastering': None, 'cll': None}
    for sd in video.get('side_data_list', []):
        kind = sd.get('side_data_type', '')
        try:
            if kind == "Mastering display metadata":
                info['mastering'] = tuple(Fraction(sd[k]) for k in MASTERING_KEYS)
            elif kind == "Content light level metadata" and int(sd['max_content']) > 0:
                info['cll'] = (int(sd['max_content']), int(sd['max_average']))
        except (KeyError, ValueError, ZeroDivisionError):
            pass
    return info


def hdr_kind(color):
    """ what has to match for HDR clips to be kept together: the HDR kind and the primaries """
    return color.get('hdr'), color.get('primaries') or "bt2020"


def hdr_plan(caps, colors, keep, ext):
    """ (out, note): what happens to HDR in an output made from clips with these colours (color_info).
    HDR is kept only when every clip is HDR of the same kind, so all of them look right side by side;
    then `out` is the output's colour, with the encoder to keep it. Otherwise `out` is None: the output is
    SDR and the HDR clips are converted. The note says which and why, for showing it. """
    hdr = [c for c in colors if c.get('hdr')]
    if not hdr:
        return None, ""
    kinds = {hdr_kind(c) for c in hdr}
    names = " and ".join(sorted({c['hdr'] for c in hdr}))
    enc = caps.hdr_encoder(ext)
    if len(hdr) == len(colors) and len(kinds) == 1 and keep and enc:
        first = hdr[0]
        mastering = {c['mastering'] for c in hdr}
        cll = [c['cll'] for c in hdr]
        out = {'hdr': first['hdr'], 'transfer': first['transfer'], 'primaries': hdr_kind(first)[1],
               'matrix': first['matrix'] if first['matrix'] in HDR_MATRICES else "bt2020nc",
               # the mastering display only when every clip has the same one; the brightest light level
               'mastering': mastering.pop() if len(mastering) == 1 else None,
               'cll': (max(c[0] for c in cll), max(c[1] for c in cll)) if all(cll) else None,
               'encoder': enc}
        return out, "Kept as HDR ({}, 10-bit {}): every clip is HDR.".format(first['hdr'], ENCODER_NAMES[enc])
    if len(hdr) < len(colors):
        why = "{} of {} clips are HDR, so all of them are made SDR to match".format(len(hdr), len(colors))
    elif len(kinds) > 1:
        why = "the clips are different kinds of HDR ({}), so all of them are made SDR".format(names) \
            if len({c['hdr'] for c in hdr}) > 1 else "the HDR clips have different colour spaces"
    elif not keep:
        why = "HDR ({}) is made SDR, because keeping it is off".format(names)
    else:
        why = "HDR ({}) is made SDR: this ffmpeg has no 10-bit encoder for {} files".format(names, ext)
    if not caps.can_tonemap:
        return None, why[0].upper() + why[1:] + "; but this ffmpeg can't convert HDR (no lut3d filter), " \
            "so the HDR clips will look washed out."
    return None, why[0].upper() + why[1:] + "."


def hdr_peak(color):
    """ the brightest the video gets, in nits: from its metadata, or the usual 1000 """
    if color.get('cll'):
        return color['cll'][0]
    if color.get('mastering') and color['mastering'][8] > 0:
        return float(color['mastering'][8])
    return 1000.0


def pq_nits(e):
    """ PQ (SMPTE ST 2084): code value 0-1 -> light in nits """
    m1, m2, c1, c2, c3 = 2610 / 16384, 2523 / 4096 * 128, 3424 / 4096, 2413 / 4096 * 32, 2392 / 4096 * 32
    p = max(e, 0.0) ** (1 / m2)
    return 10000 * (max(p - c1, 0.0) / (c2 - c3 * p)) ** (1 / m1)


def hlg_nits(r, g, b, peak=1000.0):
    """ HLG: code values 0-1 -> the light in nits a display of `peak` nits shows (BT.2100's OOTF) """
    a, b_, c = 0.17883277, 0.28466892, 0.55991073
    r, g, b = (x * x / 3 if x <= 0.5 else (math.exp((x - c) / a) + b_) / 12 for x in (max(r, 0.0), max(g, 0.0), max(b, 0.0)))
    ys = 0.2627 * r + 0.6780 * g + 0.0593 * b
    gain = peak * ys ** 0.2 if ys > 0 else 0.0
    return r * gain, g * gain, b * gain


def mobius(x, peak, j=0.3):
    """ the tone curve: unchanged up to j, then bends so that `peak` comes out as 1 (as ffmpeg's tonemap) """
    if x <= j:
        return x
    a = -j * j * (peak - 1) / (j * j - 2 * j + peak)
    b = (j * j - 2 * j * peak + peak) / max(peak - 1, 1e-6)
    return (b * b + 2 * b * j + j * j) / (b - a) * (x + a) / (x + b)


_lut_lock = threading.Lock()


def sdr_lut(color):
    """ a 3D LUT (.cube) taking this HDR's RGB to SDR BT.709 RGB: to light (100 nits is SDR's white), to
    BT.709's primaries, the highlights brought down into SDR's range by a curve that leaves the mid-tones
    as they were graded (scaling R, G and B alike, so colours keep their hue), then encoded for an SDR
    display (gamma 2.4, BT.1886). Made once a session for each kind of HDR and peak brightness. """
    kind = color['hdr']
    prim = color.get('primaries') if color.get('primaries') in TO_BT709 else "bt2020"
    peak = 1000 if kind == "HLG" else max(100, int(round(hdr_peak(color) / 50)) * 50)
    path = os.path.join(session_dir("lut"), "{}-{}-{}-{}.cube".format(kind, prim, peak, LUT_SIZE))
    with _lut_lock:
        if os.path.exists(path):
            return path
        n, m = LUT_SIZE, TO_BT709[prim]
        steps = [i / (n - 1) for i in range(n)]
        nits = [pq_nits(v) for v in steps]
        top = peak / 100
        lines = ["LUT_3D_SIZE {}".format(n)]
        for bi in range(n):  # red changes fastest
            for gi in range(n):
                for ri in range(n):
                    if kind == "HLG":
                        r, g, b = (x / 100 for x in hlg_nits(steps[ri], steps[gi], steps[bi], peak))
                    else:
                        r, g, b = nits[ri] / 100, nits[gi] / 100, nits[bi] / 100
                    r, g, b = (m[0][0] * r + m[0][1] * g + m[0][2] * b, m[1][0] * r + m[1][1] * g + m[1][2] * b,
                               m[2][0] * r + m[2][1] * g + m[2][2] * b)
                    sig = max(r, g, b, 1e-6)
                    k = mobius(sig, top) / sig
                    lines.append("{:.6f} {:.6f} {:.6f}".format(
                        *(min(max(x * k, 0.0), 1.0) ** (1 / 2.4) for x in (r, g, b))))
        tmp = "{}.{}.tmp".format(path, threading.get_ident())
        with open(tmp, "w") as f:
            f.write("\n".join(lines) + "\n")
        os.replace(tmp, path)
    return path


def sdr_filter(color, rgb=False):
    """ ffmpeg filters that turn HDR (PQ or HLG) into SDR BT.709, with a LUT (sdr_lut) and filters every
    ffmpeg has. Gives yuv420p tagged as BT.709, or 8-bit RGB with rgb (for pictures). """
    matrix = "bt709" if color.get('matrix') == "bt709" else "bt2020"
    f = "scale=in_color_matrix={}:in_range={},format=gbrp16le,lut3d=file={}:interp=tetrahedral".format(
        matrix, "pc" if color.get('range') == "pc" else "tv", ff_quote(sdr_lut(color)))
    if rgb:
        return f + ",format=rgb24"
    return f + (",scale=out_color_matrix=bt709:out_range=tv,format=yuv420p,"
                "setparams=range=tv:color_primaries=bt709:color_trc=bt709:colorspace=bt709")


def needs_sdr(caps, color, hdr_out):
    """ whether a clip with this colour is converted to SDR for an output kept as hdr_out (None: SDR) """
    return bool(color and color.get('hdr') and not hdr_out and caps.can_tonemap)


def x265_mastering(m):
    """ x265's master-display: chromaticities in 1/50000, luminance in 1/10000 nits """
    v = [round(x * 50000) for x in m[:8]] + [round(m[8] * 10000), round(m[9] * 10000)]
    return "G({},{})B({},{})R({},{})WP({},{})L({},{})".format(*v)


def hdr_video_args(s):
    """ encoder options that keep HDR: 10 bits a sample, the colour tags, and (HEVC) the mastering display
    and light level, which HDR players use to fit the picture to the screen """
    h = s.hdr
    enc = h['encoder']
    if enc == "libvpx-vp9":
        v = ["-c:v", "libvpx-vp9", "-crf", str(min(63, s.crf + 12)), "-b:v", "0", "-row-mt", "1",
             "-deadline", "good", "-cpu-used", "3", "-profile:v", "2"]
    elif enc == "libx265":
        # x265's CRF gives about the same quality as x264's a few steps lower
        params = ["log-level=error"]
        if h['mastering']:
            params.append("master-display=" + x265_mastering(h['mastering']))
        if h['cll']:
            params.append("max-cll={},{}".format(*h['cll']))
        v = ["-c:v", "libx265", "-preset", s.preset, "-crf", str(min(51, s.crf + 4)), "-x265-params", ":".join(params)]
    else:
        v = ["-c:v", "libx264", "-preset", s.preset, "-crf", str(s.crf)]
    return v + ["-pix_fmt", HDR_PIX_FMT, "-color_primaries", h['primaries'], "-color_trc", h['transfer'],
                "-colorspace", h['matrix'], "-color_range", "tv"]


def parse_probe(info):
    """ turn ffprobe's json into the few facts we need """
    video, audio = get_streams(info.get('streams', []))
    if not video:
        raise UserError("No video or picture in this file.")
    fmt = info.get('format', {})
    fmt_name = fmt.get('format_name', '')
    try:
        # mkv/webm files only record the duration on the container, not on each stream
        duration = float(video.get('duration') or fmt.get('duration') or 0)
    except ValueError:
        duration = 0.0
    nb_frames = video.get('nb_frames')
    is_image = (fmt_name == 'image2' or fmt_name.endswith('_pipe') or duration < 0.1 or nb_frames == "1")
    width, height = int(video.get('width') or 0), int(video.get('height') or 0)
    if not width or not height:
        raise UserError("The video has no size (the file may be damaged).")
    try:
        sar = Fraction(video.get('sample_aspect_ratio', '1:1').replace(':', '/'))
    except (ValueError, ZeroDivisionError):
        sar = Fraction(1)
    if sar <= 0:
        sar = Fraction(1)
    rotation = get_rotation(video)
    # the video could be rotated. If so, ffmpeg turns it upright, swapping the width and height.
    if rotation % 180 != 0:
        width, height = height, width
        sar = 1 / sar
    fps = get_fps(video)
    try:
        start = float(fmt.get('start_time') or 0)  # ffmpeg's times are counted from here; ffprobe's aren't
    except ValueError:
        start = 0.0
    return {
        'start': start,
        'width': width, 'height': height, 'sar': sar, 'rotation': rotation,
        'fps': fps, 'duration': duration, 'is_image': is_image,
        'video_index': video['index'], 'audio_index': audio.get('index'),
        'vcodec': video.get('codec_name', '?'),
        'color': color_info(video),
    }


def probe_file(caps, path, job):
    if not os.path.exists(path):
        raise UserError("File not found.")
    if os.path.isdir(path):
        raise UserError("This is a folder.")
    if not os.access(path, os.R_OK):
        raise UserError("Permission denied.")
    if not caps.ffprobe:
        raise UserError("ffprobe is not installed.", install_hint("ffmpeg"))
    out, _ = job.run([caps.ffprobe, "-v", "error", "-print_format", "json",
                      "-show_format", "-show_streams", path], timeout=60)
    try:
        info = json.loads(out.decode("utf-8", "replace"))
    except ValueError:
        raise UserError("ffprobe gave an answer that couldn't be read.", out[:2000].decode("utf-8", "replace"))
    return parse_probe(info)


# ---------------------------------------------------------------- temporary files (RAM only)

SESSION_PREFIX = "vid-combine-"
_session_dir = None
_session_lock = threading.Lock()


def ram_root():
    """ a RAM-backed folder (tmpfs): whatever is in it is gone after a restart """
    try:
        with open("/proc/self/mounts") as f:
            mounts = [line.split() for line in f]
    except OSError:
        mounts = []

    def fstype(path):
        real, best, kind = os.path.realpath(path), "", ""
        for m in mounts:
            if len(m) > 2 and (real == m[1] or real.startswith(m[1].rstrip("/") + "/")) and len(m[1]) > len(best):
                best, kind = m[1], m[2]
        return kind
    for d in ("/dev/shm", os.environ.get("XDG_RUNTIME_DIR"), "/run/user/{}".format(os.getuid())):
        if d and os.path.isdir(d) and os.access(d, os.W_OK | os.X_OK) and fstype(d) in ("tmpfs", "ramfs"):
            return d
    return None


def session_dir(sub=None):
    """ this run's folder for everything temporary (clip parts, previews, motion data, lists).
    It is in RAM, so nothing survives a restart, and it is deleted when the app closes. """
    global _session_dir
    with _session_lock:
        if _shutting_down.is_set():
            raise Cancelled()  # it has been (or is about to be) deleted; don't make it again
        if _session_dir is None or not os.path.isdir(_session_dir):
            root = ram_root()
            if root is None:
                raise UserError("There is no RAM folder for temporary files (/dev/shm or $XDG_RUNTIME_DIR), "
                                "so nothing can be encoded.",
                                "Vid Combine keeps all temporary files in RAM so none are left on disk. "
                                "Make sure /dev/shm is mounted as tmpfs.")
            _session_dir = tempfile.mkdtemp(prefix="{}{}-".format(SESSION_PREFIX, os.getpid()), dir=root)
        d = os.path.join(_session_dir, sub) if sub else _session_dir
    os.makedirs(d, exist_ok=True)
    return d


def remove_session_dir():
    """ for shutdown (after kill_all_children) """
    with _session_lock:
        _shutting_down.set()
        if _session_dir:
            shutil.rmtree(_session_dir, ignore_errors=True)


def ram_full_message():
    root = ram_root() or "RAM"
    try:
        size = shutil.disk_usage(root).total / 2**20
        where = "{} ({:.0f} MB)".format(root, size)
    except OSError:
        where = root
    return ("The RAM folder for temporary files, {}, is full. Close other programs, combine fewer or shorter "
            "clips at a time, or make it bigger (it is usually half of your memory).".format(where))


def fmt_bytes(n):
    for unit in ("bytes", "KB", "MB", "GB"):
        if n < 1024:
            return "{:.0f} {}".format(n, unit) if unit in ("bytes", "KB") else "{:.1f} {}".format(n, unit)
        n /= 1024
    return "{:.1f} TB".format(n)


def memory_available():
    """ bytes of memory the system can still hand out without swapping (MemAvailable), or None """
    try:
        with open("/proc/meminfo") as f:
            for line in f:
                if line.startswith("MemAvailable:"):
                    return int(line.split()[1]) * 1024
    except (OSError, ValueError, IndexError):
        pass
    return None


def ram_warning(need, freed, root):
    """ a warning if `need` more bytes of temporary files may not fit, else None.
    `freed` is what this run deletes first (parts from earlier runs it doesn't use). """
    problems = []
    try:
        room = shutil.disk_usage(root).free + freed
        if need > 0.8 * room:
            problems.append("{} has only {} free, so it will probably stop partway with a message"
                            .format(root, fmt_bytes(room)))
    except OSError:
        pass
    mem = memory_available()
    if mem is not None and need > 0.8 * (mem + freed):
        problems.append("only {} of memory is available, so the computer may slow down or the system may "
                        "close other programs".format(fmt_bytes(mem + freed)))
    if not problems:
        return None
    return ("The temporary files for this need roughly {} of RAM, but {}.\n\nCombining fewer or shorter "
            "clips at a time, a lower quality, or a smaller size needs less.".format(fmt_bytes(need),
                                                                                  "; and ".join(problems)))


def remove_stale_temporary_files():
    """ clean up after sessions that ended without doing it themselves (a crash) """
    root = ram_root()
    if root:
        for name in os.listdir(root):
            m = re.match(re.escape(SESSION_PREFIX) + r"(\d+)-", name)
            path = os.path.join(root, name)
            try:
                if m and os.stat(path).st_uid == os.getuid() and not os.path.exists("/proc/" + m.group(1)):
                    shutil.rmtree(path, ignore_errors=True)
            except OSError:
                pass
    # earlier versions kept a log and temporary files in the cache folder on disk
    shutil.rmtree(OLD_CACHE_DIR, ignore_errors=True)


def remove_stale_partials(folder):
    """ a hidden .partial output left in the save folder by a session that crashed while saving """
    try:
        names = os.listdir(folder)
    except OSError:
        return
    for name in names:
        m = re.match(r"\..+\.partial-(\d+)\.[^.]+$", name)
        path = os.path.join(folder, name)
        try:
            if m and os.stat(path).st_uid == os.getuid() and not os.path.exists("/proc/" + m.group(1)):
                os.remove(path)
        except OSError:
            pass


# ---------------------------------------------------------------- clips

DEFAULT_STAB = {
    'enabled': False,
    'shakiness': 5,       # 1-10: how shaky the footage is (analysis)
    'accuracy': 15,       # 1-15: accuracy of the motion detection (analysis)
    'smoothing': 15,      # frames before and after used to smooth the camera path
    'zoom_mode': 'auto',  # auto: zoom just enough to hide edges; adaptive; none
    'zoom': 0,            # extra zoom in percent
    'edges': 'keep',      # keep: fill with the previous frame; black
}


class Clip:
    _ids = itertools.count(1)

    def __init__(self, path):
        self.id = next(Clip._ids)
        # absolute, so a name like "-x.mp4" or "concat:x" can't be taken for an option or a protocol
        self.path = os.path.abspath(path)
        self.name = os.path.basename(self.path)
        self.state = 'probing'  # probing | ok | error
        self.error = None
        self.removed = False
        self.width = self.height = 0
        self.sar = Fraction(1)
        self.fps = None
        self.duration = 0.0
        self.is_image = False
        self.video_index = None
        self.audio_index = None
        self.rotation = 0
        self.vcodec = ""
        self.color = {}  # color_info: whether it is HDR, and its colour space
        # edits
        self.crop = None  # (x, y, w, h) in pixels of the upright frame
        self.trim_in = 0.0
        self.trim_out = None
        self.image_duration = 3.0
        self.muted = False
        self.rotate = 0  # degrees clockwise, any angle in [0, 360)
        self.hflip = False  # then mirrored left-right (any other mix of turns and mirrors comes to this)
        self.mirror_v = False  # only for showing it: the mirror is shown as top-bottom (see view_turn)
        self.stab = dict(DEFAULT_STAB)
        # background work
        self.stab_state = 'off'  # off | analyzing | ready | error
        self.stab_progress = 0.0
        self.stab_error = None
        self.stab_job = None
        self.proxy = None  # the stabilized preview: {key, path, width, height, start}
        self.proxy_state = 'none'  # none | rendering | ready | error
        self.proxy_progress = 0.0
        self.proxy_job = None
        self.thumb = None  # the whole (turned) frame; the editor draws the crop on top of it
        self.thumb_orient = (0, False)
        self.list_thumb = None  # what the list shows: cropped like the clip, from its kept part
        self.list_thumb_for = None  # the (crop, time) list_thumb was made for
        self.thumb_failed = False
        self.edit_position = None  # where the editor panel was, to return there
        self.strip = {}  # filmstrip: key (its time in ms) -> (time, texture)
        self.strip_requested = set()  # the keys asked for
        self._listeners = []

    def apply_probe(self, info):
        for k, v in info.items():
            setattr(self, k, v)
        self.state = 'ok'

    @property
    def orient(self):
        return (self.rotate, self.hflip)

    # the picture as you see it: after turning it by self.rotate (the crop is measured on this). Turned
    # by an angle that isn't a quarter turn, it is the box around the picture, in square pixels.
    @property
    def vw(self):
        return self.view_size[0]

    @property
    def vh(self):
        return self.view_size[1]

    @property
    def view_size(self):
        q, fine = turn_parts(self.rotate)
        if fine:
            return rotated_size(square_width(self.width, self.sar), self.height, self.rotate)
        return (self.height, self.width) if q % 2 else (self.width, self.height)

    @property
    def vsar(self):
        q, fine = turn_parts(self.rotate)
        return 1 if fine else 1 / self.sar if q % 2 else self.sar

    @property
    def view_turn(self):
        """ the orientation as the editor shows it: (angle, mirrored left-right, mirrored top-bottom), the
        picture mirrored first and then turned by the angle (clockwise, -180 to 180) """
        v = self.mirror_v
        h = self.hflip != v
        r = self.rotate
        angle = r if not h and not v else -r if h and not v else 180 - r if v and not h else r - 180
        angle = round((angle + 180) % 360 - 180, 3)
        return (180 if angle == -180 else angle), h, v

    @staticmethod
    def stored_turn(angle, h, v):
        """ (rotate, hflip) for a view_turn: mirroring both ways is a half turn, top-bottom is left-right
        and a half turn, and a mirror before a turn is the same as the opposite turn before the mirror """
        r, hflip = (angle + 180, False) if h and v else (-angle, True) if h else (180 - angle, True) if v \
            else (angle, False)
        return round(r % 360, 3) % 360, hflip

    @property
    def has_audio(self):
        return self.audio_index is not None and not self.is_image

    @property
    def effective_duration(self):
        if self.is_image:
            return self.image_duration
        end = self.trim_out if self.trim_out is not None else self.duration
        return max(0.0, end - (self.trim_in or 0.0))

    @property
    def effective_crop(self):
        """ the crop, or None when it covers the whole frame """
        if not self.crop or tuple(self.crop) == (0, 0, self.vw, self.vh):
            return None
        return self.crop

    @property
    def display_size(self):
        """ size of the (cropped) clip in square pixels """
        w, h = self.effective_crop[2:] if self.effective_crop else (self.vw, self.vh)
        return (max(2, int(round(w * self.vsar))), h)

    @property
    def stab_on(self):
        return self.stab['enabled'] and not self.is_image

    @property
    def hdr(self):
        """ "PQ" or "HLG" for an HDR video, None for SDR """
        return self.color.get('hdr')

    def listen(self, fn):
        self._listeners.append(fn)

    def unlisten(self, fn):
        if fn in self._listeners:
            self._listeners.remove(fn)

    def emit(self, what):
        for fn in list(self._listeners):
            fn(self, what)


def file_identity(path):
    try:
        st = os.stat(path)
        return "{}|{}|{}".format(os.path.realpath(path), st.st_mtime_ns, st.st_size)
    except OSError:
        return os.path.realpath(path)


def rotate_filter(degrees):
    """ ffmpeg filter that turns the picture clockwise by 0/90/180/270 degrees, or None """
    return {90: "transpose=clock", 180: "hflip,vflip", 270: "transpose=cclock"}.get(degrees % 360)


def turn_parts(rotate):
    """ a turn of `rotate` degrees clockwise as (quarter turns 0-3, the rest: -45 to 45 degrees) """
    q = int(round(rotate / 90.0))
    return q % 4, round(rotate - 90 * q, 3)


def fine_radians(fine):
    """ the angle as the rotate filter is given it, so sizes worked out here match its own """
    return float("{:.8f}".format(math.radians(fine)))


def square_width(width, sar):
    """ the width once the pixels are made square, as the filter before a turn by any angle does """
    return int(math.ceil(width * float(sar) / 2)) * 2


def rotated_size(w, h, rotate):
    """ the size of a w x h picture turned by `rotate` degrees; for an angle that isn't a quarter turn,
    of the box around it (even, like the rotate filter is told to make it) """
    q, fine = turn_parts(rotate)
    if q % 2:
        w, h = h, w
    if not fine:
        return w, h
    a = abs(fine_radians(fine))
    c, s = math.cos(a), math.sin(a)
    return int(math.ceil((w * c + h * s) / 2)) * 2, int(math.ceil((w * s + h * c) / 2)) * 2


def straight_crop(w, h, rotate):
    """ for a w x h picture turned by an angle that isn't a quarter turn: the largest rectangle of its
    shape that is all picture, without the corners of the box around it, as (x, y, w, h) in that box """
    q, fine = turn_parts(rotate)
    if not fine:
        return None
    bw, bh = rotated_size(w, h, rotate)
    if q % 2:
        w, h = h, w
    a = abs(fine_radians(fine))
    c, s = math.cos(a), math.sin(a)
    A, B = w / 2, h / 2
    k = min(A / (A * c + B * s), B / (A * s + B * c))
    cw = min(bw, max(MIN_CROP, int(w * k) - 2))  # a pixel in from each edge, clear of the blended border
    ch = min(bh, max(MIN_CROP, int(h * k) - 2))
    return ((bw - cw) // 2, (bh - ch) // 2, cw, ch)


def orient_filter(orient):
    """ ffmpeg filters for a clip's (rotate, hflip): turn clockwise (quarter turns exactly, then any rest
    with square pixels, filling the corners with black), then mirror left-right; or None """
    rotate, hflip = orient
    q, fine = turn_parts(rotate)
    f = []
    if fine:
        f.append("scale=ceil(iw*sar/2)*2:ih,setsar=1")
    f.append(rotate_filter(q * 90))
    if fine:
        a = fine_radians(fine)
        f.append("rotate=a={0}:ow=ceil(rotw({1})/2)*2:oh=ceil(roth({1})/2)*2:fillcolor=black".format(a, abs(a)))
    if hflip:
        f.append("hflip")
    return ",".join(x for x in f if x) or None


def mirror_rect(rect, w, h, horizontal):
    """ a rectangle in a w x h picture, moved to where it is once the picture is mirrored """
    x, y, rw, rh = rect
    return (w - x - rw, y, rw, rh) if horizontal else (x, h - y - rh, rw, rh)


def rotate_rect(rect, w, h, degrees):
    """ a rectangle in a w x h picture, moved to where it is once the picture turns clockwise """
    x, y, rw, rh = rect
    for _ in range((degrees % 360) // 90):
        x, y, rw, rh, w, h = h - y - rh, x, rh, rw, h, w
    return (x, y, rw, rh)


def clip_range(clip):
    """ (start, length or None for "to the end") of the part of a video that is kept """
    return clip.trim_in, (None if clip.trim_out is None else clip.trim_out - clip.trim_in)


def seek_args(start, length):
    """ input options that select the kept part of a clip """
    return (["-ss", secs(start)] if start > 0 else []) + (["-t", secs(length)] if length is not None else [])


def stab_analysis_spec(clip):
    """ everything the vid.stab analysis depends on; computed on the main thread.
    Only the kept part is analyzed, and every pass seeks the same way (seek_args), so the
    motion data lines up frame for frame with the frames the transform sees. """
    st = clip.stab
    start, length = clip_range(clip)
    key = hashlib.sha1("v2|{}|{}|{}|{}|{}|{}".format(
        file_identity(clip.path), clip.video_index, st['shakiness'], st['accuracy'], secs(start),
        "end" if length is None else secs(length)).encode()).hexdigest()
    return {'path': clip.path, 'video_index': clip.video_index, 'shakiness': st['shakiness'],
            'accuracy': st['accuracy'], 'start': start, 'length': length, 'duration': clip.effective_duration,
            'key': key, 'trf': os.path.join(session_dir("stab"), key + ".trf")}


_analysis_locks = {}
_analysis_locks_lock = threading.Lock()


def run_stab_analysis(caps, spec, job, on_progress):
    """ vid.stab pass 1: track the camera motion and write it to spec['trf'] (cached) """
    with _analysis_locks_lock:
        lock = _analysis_locks.setdefault(spec['key'], threading.Lock())
    with lock:
        if os.path.exists(spec['trf']):
            on_progress(1.0)
            return spec['trf']
        tmp = "{}.{}.tmp".format(spec['trf'], os.getpid())
        vf = "setpts=PTS-STARTPTS,vidstabdetect=shakiness={}:accuracy={}:result={}".format(
            spec['shakiness'], spec['accuracy'], ff_quote(tmp))
        cmd = ([caps.ffmpeg, "-nostdin", "-hide_banner", "-loglevel", "error", "-y", "-progress", "pipe:1", "-nostats"]
               + seek_args(spec['start'], spec['length'])
               + ["-i", spec['path'], "-map", "0:{}".format(spec['video_index']), "-vf", vf, "-f", "null", "-"])
        try:
            job.run_progress(cmd, spec['duration'], on_progress, background=True)
            os.replace(tmp, spec['trf'])
        finally:
            if os.path.exists(tmp):
                os.remove(tmp)
        return spec['trf']


def stab_filter(method, stab, trf):
    if method == "vidstab":
        optzoom = {"auto": 1, "adaptive": 2, "none": 0}[stab['zoom_mode']]
        return ("vidstabtransform=input={}:smoothing={}:optzoom={}:zoom={}:crop={}:interpol=bicubic"
                .format(ff_quote(trf), int(stab['smoothing']), optzoom, stab['zoom'], stab['edges']))
    if method == "deshake":
        return "deshake=edge={}".format("blank" if stab['edges'] == 'black' else "mirror")
    return None


def proxy_size(clip, max_h=720):
    h = min(clip.height, max_h)
    h -= h % 2
    return round_up_even(h * clip.width * clip.sar / clip.height), h


def proxy_spec(caps, clip):
    """ the stabilized low-res preview of the kept part of a clip (the crop is drawn on top, not baked in) """
    method = caps.stab_method
    analysis = stab_analysis_spec(clip) if method == "vidstab" else None
    st = clip.stab
    start, length = clip_range(clip)
    sdr = sdr_filter(clip.color) if needs_sdr(caps, clip.color, None) else None
    key = hashlib.sha1("p3|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}".format(
        file_identity(clip.path), method, analysis and analysis['key'], st['smoothing'], st['zoom_mode'],
        st['zoom'], st['edges'], secs(start), "end" if length is None else secs(length), sdr).encode()).hexdigest()
    w, h = proxy_size(clip)
    return {'key': key, 'method': method, 'analysis': analysis, 'stab': dict(st), 'path': clip.path,
            'video_index': clip.video_index, 'audio_index': clip.audio_index, 'start': start, 'length': length,
            'duration': clip.effective_duration, 'width': w, 'height': h, 'sdr': sdr,
            'out': os.path.join(session_dir("proxy"), key + ".mp4")}


def render_proxy(caps, spec, job, on_progress):
    if os.path.exists(spec['out']):
        return spec['out']
    trf = spec['analysis'] and spec['analysis']['trf']
    # HDR is made SDR first: the stabilizers only work in 8 bits, too few for HDR without banding
    vf = ",".join(filter(None, ["setpts=PTS-STARTPTS", spec['sdr'], stab_filter(spec['method'], spec['stab'], trf),
                                "scale={}:{},setsar=1,format=yuv420p".format(spec['width'], spec['height'])]))
    tmp = spec['out'] + ".{}.tmp.mp4".format(os.getpid())
    cmd = ([caps.ffmpeg, "-nostdin", "-hide_banner", "-loglevel", "error", "-y", "-progress", "pipe:1", "-nostats"]
           + seek_args(spec['start'], spec['length'])
           + ["-i", spec['path'], "-map", "0:{}".format(spec['video_index'])])
    if spec['audio_index'] is not None:
        cmd += ["-map", "0:{}".format(spec['audio_index']), "-c:a", "aac", "-b:a", "128k"]
    cmd += ["-vf", vf] + preview_codec_args(caps) + [tmp]
    try:
        job.run_progress(cmd, spec['duration'], on_progress, background=True)
        os.replace(tmp, spec['out'])
    finally:
        if os.path.exists(tmp):
            os.remove(tmp)
    return spec['out']


# ---------------------------------------------------------------- frames

def extract_rgb(caps, path, stream_index, t, w, h, job, accurate=True, background=False, crop=None,
                orient=(0, False), color=None):
    """ one frame (turned and mirrored per `orient`, then cropped to (x, y, w, h)) as raw RGB bytes
    of exactly w x h pixels. An HDR frame (per `color`, the video's color_info) is made SDR, as it
    would look washed out shown as it is. """
    vf = "scale={}:{}:flags=area".format(w, h)
    if needs_sdr(caps, color, None):
        vf += "," + sdr_filter(color, rgb=True)  # after the scale, so only the small picture is converted
    if crop:
        vf = "crop={2}:{3}:{0}:{1}:exact=1,".format(*crop) + vf
    if orient_filter(orient):
        vf = orient_filter(orient) + "," + vf
    seek = ["-ss", secs(t)] if t else []
    attempts = []
    if not accurate:
        # any frame near t will do: decode only keyframes, which is several times faster (a 4K HEVC frame:
        # 0.1 s instead of 0.45 s). That gives the first keyframe from t on, or, when there is none after
        # t, the first one in the video.
        nokey = ["-skip_frame", "nokey", "-threads", "1"]
        attempts += [nokey + seek, nokey] if seek else [nokey]
    attempts.append(seek)
    if t:
        attempts.append(["-sseof", "-1"])  # past the last frame there is nothing; take one near the end
    for args in attempts:
        cmd = [caps.ffmpeg, "-nostdin", "-hide_banner", "-loglevel", "error"] + args
        cmd += ["-i", path, "-map", "0:{}".format(stream_index), "-frames:v", "1",
                "-vf", vf, "-f", "rawvideo", "-pix_fmt", "rgb24", "pipe:1"]
        try:
            out, _ = job.run(cmd, timeout=60, background=background)
        except UserError:
            if args is attempts[-1]:
                raise
            continue
        if len(out) == w * h * 3:
            return out
    raise UserError("Couldn't read a frame from {}.".format(os.path.basename(path)))


def frame_size(w, h, max_side):
    scale = min(1.0, max_side / max(w, h))
    return max(2, int(w * scale)), max(2, int(h * scale))


def _plain_line(px, ref, tol, spare):
    """ is the line of RGB bytes `px` all (but `spare` pixels) within `tol` of the colour `ref`? """
    for c in range(3):
        near = bytes(range(max(0, ref[c] - tol), min(255, ref[c] + tol) + 1))
        if len(px[c::3].translate(None, near)) > spare:  # what is left is the bytes too far from it
            return False
    return True


def _line_colour(px):
    """ the median colour of a line of RGB bytes """
    return tuple(sorted(px[c::3])[len(px) // 6] for c in range(3))


def find_borders(data, w, h, tol=24, spare=0.004):
    """ the bars of one even colour around a frame of RGB bytes, as (left, right, top, bottom) in
    pixels: each side's own colour (black bars, a white frame, a coloured matte), allowing for noise.
    None for a frame that is all one colour (a fade, a blank frame): it says nothing about the bars. """
    stride = w * 3
    row = lambda y: data[y * stride:(y + 1) * stride]
    col = lambda x: b"".join(data[y * stride + x * 3:y * stride + x * 3 + 3] for y in range(h))
    sides = {}
    for side, line, n, length in (("top", row, h, w), ("bottom", lambda i: row(h - 1 - i), h, w),
                                  ("left", col, w, h), ("right", lambda i: col(w - 1 - i), w, h)):
        ref = _line_colour(line(0))
        k = 0
        while k < n and _plain_line(line(k), ref, tol, int(length * spare)):
            k += 1
        if k == n:
            return None
        sides[side] = k
    return sides["left"], sides["right"], sides["top"], sides["bottom"]


def detect_crop(caps, clip, job):
    """ the borders of one even colour (any colour) around the picture: looked for in a few frames
    across the kept part, and only what is a border in all of them. (x, y, w, h), or None. """
    if clip.is_image:
        times = [0]
    else:
        start = clip.trim_in
        end = clip.trim_out if clip.trim_out is not None else clip.duration
        times = [start + (end - start) * f for f in (0.1, 0.3, 0.5, 0.7, 0.9)]
    w, h = clip.vw, clip.vh
    found = []
    for t in times:
        job.check()
        data = extract_rgb(caps, clip.path, clip.video_index, t, w, h, job, accurate=False, background=True,
                           orient=clip.orient, color=clip.color)
        b = find_borders(data, w, h)
        if b:
            found.append(b)
    if not found:
        return None
    left, right, top, bottom = (min(f[i] for f in found) for i in range(4))
    if w - left - right < MIN_CROP or h - top - bottom < MIN_CROP:
        return None
    return (left, top, w - left - right, h - top - bottom)


# ---------------------------------------------------------------- the ffmpeg command

class RenderSettings:
    def __init__(self, width, height, fps, mute_all=False, crf=20, preset="medium", ext=".mkv"):
        self.width, self.height, self.fps = width, height, fps
        self.mute_all, self.crf, self.preset, self.ext = mute_all, crf, preset, ext
        self.hdr = None  # the output's colour when HDR is kept (hdr_plan), None for SDR


def default_settings(clips):
    """ output size and fps chosen from the clips (as the old script did) """
    usable = [c for c in clips if c.state == 'ok']
    if not usable:
        return 1920, 1080, Fraction(30)
    sizes = [c.display_size for c in usable]
    # pick the size from the videos; only use the images' sizes if there are no videos
    video_sizes = [c.display_size for c in usable if not c.is_image]
    w, h = get_optimal_size(video_sizes or sizes)
    fpss = [c.fps for c in usable if c.fps and not c.is_image]
    fps = snap_fps(max(fpss)) if fpss else Fraction(30)
    return round_up_even(w), round_up_even(h), fps


def preview_codec_args(caps):
    enc = caps.h264_encoder
    if enc == "libx264":
        return ["-c:v", "libx264", "-preset", "ultrafast", "-crf", "26", "-g", "12"]
    if enc == "libopenh264":
        return ["-c:v", "libopenh264", "-b:v", "2M", "-g", "12"]
    return ["-c:v", "mpeg4", "-q:v", "5", "-g", "12"]


def codec_args(caps, s):
    if s.ext == ".webm":
        if "libvpx-vp9" not in caps.encoders or "libopus" not in caps.encoders:
            raise UserError("This ffmpeg can't write .webm files (libvpx-vp9 or libopus is missing). "
                            "Use .mkv or .mp4 instead.")
        if s.hdr:
            return hdr_video_args(s), ["-c:a", "libopus", "-b:a", "128k"]
        return (["-c:v", "libvpx-vp9", "-crf", str(min(63, s.crf + 12)), "-b:v", "0", "-row-mt", "1",
                 "-deadline", "good", "-cpu-used", "3"], ["-c:a", "libopus", "-b:a", "128k"])
    if s.hdr:
        return hdr_video_args(s), ["-c:a", "aac", "-b:a", "160k"]
    enc = caps.h264_encoder
    if enc == "libx264":
        v = ["-c:v", "libx264", "-preset", s.preset, "-crf", str(s.crf)]
    elif enc == "libopenh264":
        v = ["-c:v", "libopenh264", "-b:v", str(int(s.width * s.height * float(s.fps) * 0.12))]
    elif enc == "mpeg4":
        v = ["-c:v", "mpeg4", "-q:v", "3"]
    else:
        raise UserError("This ffmpeg has no usable video encoder.", install_hint("ffmpeg"))
    return v, ["-c:a", "aac", "-b:a", "160k"]


PREVIEW_HEIGHT = 360


def output_frame(s, preview):
    W, H = s.width, s.height
    if preview and H > PREVIEW_HEIGHT:
        W, H = round_up_even(W * PREVIEW_HEIGHT / H), PREVIEW_HEIGHT
    return W, H


def part_spec(caps, c, s, parts_dir, preview=False):
    """ how to encode one clip into its part of the output. Each clip is its own small ffmpeg job,
    so progress shows clip by clip and an unchanged clip's part can be reused next time. A preview is
    always SDR; otherwise HDR is kept as s.hdr says, or the clip is made SDR. """
    W, H = output_frame(s, preview)
    hdr_out = None if preview else s.hdr
    sdr = sdr_filter(c.color) if needs_sdr(caps, c.color, hdr_out) else None
    fps = "{}/{}".format(s.fps.numerator, s.fps.denominator)
    method = caps.stab_method if c.stab_on else None
    analysis = stab_analysis_spec(c) if method == "vidstab" else None
    cmd = [caps.ffmpeg, "-nostdin", "-hide_banner", "-loglevel", "warning", "-y", "-progress", "pipe:1", "-nostats"]
    if not c.is_image:
        cmd += seek_args(*clip_range(c))
    cmd += ["-i", c.path]

    v = []
    if c.is_image:
        v.append("loop=loop=-1:size=1:start=0,setpts=N/({})/TB,trim=duration={}".format(fps, secs(c.image_duration)))
    else:
        v.append("setpts=PTS-STARTPTS")
        if method:
            if sdr:  # the stabilizers only work in 8 bits, too few for HDR without banding: SDR first
                v.append(sdr)
                sdr = None
            v.append(stab_filter(method, c.stab, analysis and analysis['trf']))
    if orient_filter(c.orient):
        v.append(orient_filter(c.orient))
    if c.effective_crop:
        x, y, w, h = c.effective_crop
        v.append("crop={}:{}:{}:{}:exact=1".format(w, h, x, y))
    # Make square pixels, scale to fit in the frame, letterbox to the exact size.
    v.append("scale=ceil(iw*sar/2)*2:ceil(ih/2)*2,setsar=1,"
             "scale={w}:{h}:force_original_aspect_ratio=decrease:force_divisible_by=2".format(w=W, h=H))
    if sdr:
        v.append(sdr)  # at the output size: converting fewer pixels is quicker
    v.append("pad={w}:{h}:(ow-iw)/2:(oh-ih)/2,setsar=1,fps={fps},format={pix},setpts=PTS-STARTPTS"
             .format(w=W, h=H, fps=fps, pix=HDR_PIX_FMT if hdr_out else "yuv420p"))
    graph = ["[0:{}]{}[v]".format(c.video_index, ",".join(v))]
    maps = ["-map", "[v]"]
    if s.mute_all:
        maps.append("-an")
    else:
        d = secs(max(0.05, c.effective_duration))
        if c.muted or not c.has_audio:
            # make sure there is _always_ an audio track
            a = "anullsrc=r=48000:cl=stereo"
        else:
            a = "[0:{}]asetpts=PTS-STARTPTS,apad=whole_dur={}".format(c.audio_index, d)
        # the sound is padded or cut to exactly the length of the clip (and kept as PCM until the
        # final join), so the parts line up with no gaps or drift
        graph.append(a + ",atrim=duration={},aformat=sample_rates=48000:sample_fmts=s16:channel_layouts=stereo[a]"
                     .format(d))
        maps += ["-map", "[a]", "-c:a", "pcm_s16le"]
    vargs = preview_codec_args(caps) if preview else codec_args(caps, s)[0]
    cmd += ["-filter_complex", ";".join(graph)] + maps + vargs + ["-map_metadata", "-1", "-map_chapters", "-1"]
    key = hashlib.sha1("part1|{}|{}".format(file_identity(c.path), shlex.join(cmd[1:])).encode()).hexdigest()
    out = os.path.join(parts_dir, key + ".mkv")
    return {'clip_id': c.id, 'name': c.name, 'cmd': cmd + [out], 'out': out, 'duration': c.effective_duration,
            'analysis': analysis}


def estimate_part_bytes(caps, c, s, preview=False):
    """ back-of-the-envelope size of one clip's part, on the generous side so a warning comes early """
    W, H = output_frame(s, preview)
    crf = 26 if preview else s.crf
    # x264 at CRF 20 typically gives 0.1-0.15 bits per pixel on camera footage (more if it is dim and grainy);
    # 0.25 leaves room for that. The size about doubles for every 6 steps lower.
    bits_per_pixel = 0.25 * 2 ** ((20 - crf) / 6)
    if not preview and s.ext != ".webm" and caps.h264_encoder == "mpeg4":
        bits_per_pixel *= 2
    video = W * H * float(s.fps) * c.effective_duration * bits_per_pixel / 8
    audio = 0 if s.mute_all else 48000 * 2 * 2 * c.effective_duration  # 16-bit stereo PCM until the join
    return video + audio


def join_command(caps, s, list_file, out, preview=False):
    """ join the parts: the video is copied, only the sound is encoded (once, for the whole video) """
    cmd = [caps.ffmpeg, "-nostdin", "-hide_banner", "-loglevel", "warning", "-y", "-progress", "pipe:1", "-nostats",
           "-f", "concat", "-safe", "0", "-i", list_file, "-map", "0:v", "-c:v", "copy"]
    if s.mute_all:
        cmd.append("-an")
    else:
        aargs = ["-c:a", "aac", "-b:a", "128k"] if preview else codec_args(caps, s)[1]
        cmd += ["-map", "0:a"] + aargs + ["-af", "aresample=async=1"]
    if (".mp4" if preview else s.ext) in (".mp4", ".mov", ".m4v"):
        cmd += ["-movflags", "+faststart"]
        if not preview and s.hdr and s.hdr['encoder'] == "libx265":
            cmd += ["-tag:v", "hvc1"]  # how Apple's players want HEVC marked
    return cmd + ["-map_metadata", "-1", "-map_chapters", "-1", out]


def write_concat_list(path, files):
    with open(path, "w", encoding="utf-8") as f:
        for name in files:
            f.write("file '{}'\n".format(name.replace("'", "'\\''")))


# ---------------------------------------------------------------- command line

def expand_paths(paths):
    """ files stay as they are; folders become the media files inside them """
    out = []
    for p in paths:
        if os.path.isdir(p):
            try:
                # hidden files are skipped, e.g. a .partial file left by an interrupted run
                inside = [os.path.join(p, n) for n in os.listdir(p) if not n.startswith(".")]
            except OSError:
                out.append(p)
                continue
            out += sorted((f for f in inside if os.path.isfile(f) and os.path.splitext(f)[1].lower() in MEDIA_EXTS),
                          key=natural_key)
        else:
            out.append(p)
    return out


def uri_to_path(uri):
    """ local path for a URI (via GVfs' FUSE mount for remote ones), or None """
    from urllib.parse import unquote, urlparse
    if uri.startswith("file://"):
        return unquote(urlparse(uri).path)
    if "://" not in uri:
        return uri
    try:
        return Gio.File.new_for_uri(uri).get_path()
    except Exception:
        return None


def started_from_nautilus():
    return any(os.environ.get(k) for k in ("NAUTILUS_SCRIPT_SELECTED_FILE_PATHS", "NAUTILUS_SCRIPT_SELECTED_URIS",
                                            "NAUTILUS_SCRIPT_CURRENT_URI"))


def collect_inputs(args):
    """ the files to start with, and notes about anything that couldn't be used """
    notes = []
    selected = os.environ.get("NAUTILUS_SCRIPT_SELECTED_FILE_PATHS", "")
    uris = os.environ.get("NAUTILUS_SCRIPT_SELECTED_URIS", "")
    paths = [f for f in selected.split("\n") if f.strip()]
    if not paths and uris.strip():
        for uri in (u.strip() for u in uris.split("\n")):
            if not uri:
                continue
            p = uri_to_path(uri)
            if p:
                paths.append(p)
            else:
                notes.append("Can't open {} (it isn't on this computer and isn't mounted).".format(uri))
    if not paths:
        paths = [uri_to_path(a) or a for a in args]
    paths = expand_paths(paths)
    return sorted(paths, key=natural_key), notes


HELP = """Usage: {prog} [OPTIONS] [FILES or FOLDERS...]

Join video clips and still images into one video, with per-clip crop,
trim, stabilization and mute. Opens a window; files can also be added there.

  --split        split each video at its cuts instead (also when this script's
                 name contains "split", e.g. a link named "Split video")
  --check        print what the installed ffmpeg supports and exit
  --version      print the version and exit
  -h, --help     show this help

Errors are shown in dialogs and printed on the terminal; nothing is saved.
"""


SPLIT_MODE = "split" in os.path.basename(sys.argv[0]).lower()


def early_cli(argv):
    """ options that don't need a window; returns the remaining arguments """
    global SPLIT_MODE
    args = []
    for a in argv:
        if a in ("-h", "--help"):
            print(HELP.format(prog=os.path.basename(sys.argv[0])))
            sys.exit(0)
        elif a == "--version":
            print(APP_NAME, VERSION)
            sys.exit(0)
        elif a == "--split":
            SPLIT_MODE = True
        elif a == "--check":
            caps = Caps()
            caps.check(Job())
            print(caps.describe())
            for kind, msg, details in caps.problems:
                print("{}: {}\n{}".format(kind.upper(), msg, details or ""))
            sys.exit(0 if caps.ok else 1)
        elif a.startswith("--") and len(a) > 2:
            fallback_dialog(APP_NAME, "Unknown option {}.\n\nRun with --help to see the options.".format(a))
            sys.exit(2)
        else:
            args.append(a)
    return args


if __name__ == "__main__":
    ARGS = early_cli(sys.argv[1:])


# ============================================================================
# GTK
# ============================================================================

Gtk = Gdk = Gsk = Gio = GLib = GObject = Graphene = Pango = Adw = None


def load_gtk():
    global Gtk, Gdk, Gsk, Gio, GLib, GObject, Graphene, Pango, Adw
    try:
        import gi
    except ImportError as e:
        fallback_dialog(APP_NAME, "PyGObject (the Python “gi” module) isn't installed for {}, so the window "
                        "can't be shown.\n\n{}".format(sys.executable, install_hint("gtk")), repr(e))
        sys.exit(1)
    try:
        for ns, v in (("Gtk", "4.0"), ("Gdk", "4.0"), ("Gsk", "4.0"), ("Graphene", "1.0"), ("Pango", "1.0")):
            gi.require_version(ns, v)
        from gi.repository import Gtk, Gdk, Gsk, Gio, GLib, GObject, Graphene, Pango
    except Exception as e:
        fallback_dialog(APP_NAME, "GTK 4 isn't available to Python ({}), so the window can't be shown.\n\n{}"
                        .format(e, install_hint("gtk")), traceback.format_exc())
        sys.exit(1)
    try:
        gi.require_version("Adw", "1")
        from gi.repository import Adw
    except Exception:
        Adw = None  # plain GTK works too, it just looks less at home on GNOME
    if not Gtk.init_check():
        fallback_dialog(APP_NAME, "Couldn't open a window: no graphical display was found (DISPLAY / "
                        "WAYLAND_DISPLAY aren't set or can't be reached).")
        sys.exit(1)


load_gtk()

CSS = """
@define-color vc_accent #3584e4;
.clip-row { padding: 6px 4px; }
.clip-row.drop-above { box-shadow: inset 0 3px 0 0 @vc_accent; }
.clip-row.drop-below { box-shadow: inset 0 -3px 0 0 @vc_accent; }
.thumb {
  border-radius: 6px;
  background-color: #8c8c8c;
  background-image: linear-gradient(45deg, #6e6e6e 25%, transparent 25%, transparent 75%, #6e6e6e 75%),
                    linear-gradient(45deg, #6e6e6e 25%, transparent 25%, transparent 75%, #6e6e6e 75%);
  background-size: 12px 12px;
  background-position: 0 0, 6px 6px;
}
.drag-handle { opacity: 0.45; }
.badges { font-size: smaller; color: @vc_accent; }
.subtitle { font-size: smaller; opacity: 0.75; }
.error-text { color: #e01b24; }
.vc-banner { padding: 6px 12px; }
.vc-banner.error { background-color: alpha(#e01b24, 0.18); }
.vc-banner.warning { background-color: alpha(#e5a50a, 0.25); }
.vc-banner.info { background-color: alpha(#3584e4, 0.15); }
.section-head { margin-top: 12px; }
.section-head.divided { margin-top: 6px; }
.section-title { font-weight: bold; }
.help-badge { min-width: 18px; min-height: 18px; border-radius: 50%; border: 1px solid alpha(currentColor, 0.4);
              font-size: smaller; font-weight: bold; opacity: 0.7; }
.help-badge:hover { opacity: 1; }
spinbutton.crop-spin { background-color: @theme_base_color; box-shadow: inset 0 0 0 1px alpha(currentColor, 0.15); }
scrolledwindow.scroll-shade > undershoot.top {
  background: linear-gradient(to bottom, alpha(black, 0.16), alpha(black, 0)); }
scrolledwindow.scroll-shade > undershoot.bottom {
  background: linear-gradient(to top, alpha(black, 0.16), alpha(black, 0)); }
.crop-kept { border: 1px dashed alpha(currentColor, 0.45); border-radius: 4px; padding: 6px; }
.hint { font-size: smaller; opacity: 0.7; }
.frameview { background-color: #1e1e1e; }
.drop-zone { border: 2px dashed alpha(currentColor, 0.25); border-radius: 12px; padding: 12px 12px 12px 18px; }
"""


def R(x, y, w, h):
    return Graphene.Rect().init(x, y, w, h)


def P(x, y):
    return Graphene.Point().init(x, y)


_colors = {}


def C(spec):
    c = _colors.get(spec)
    if c is None:
        c = _colors[spec] = Gdk.RGBA()
        c.parse(spec)
    return c


def draw_checker(snap, rect, tile=10):
    """ a grey checkerboard: the usual sign for "no picture here", clearly unlike black """
    snap.push_repeat(rect, R(0, 0, 2 * tile, 2 * tile))
    snap.append_color(C("#8c8c8c"), R(0, 0, 2 * tile, 2 * tile))
    snap.append_color(C("#6e6e6e"), R(0, 0, tile, tile))
    snap.append_color(C("#6e6e6e"), R(tile, tile, tile, tile))
    snap.pop()


def load_css(provider, css):
    """ GTK 4.12 has load_from_string; before that load_from_data, which takes bytes in older bindings
    (Ubuntu 22.04's GTK 4.6) and a string with its length in newer ones """
    if hasattr(provider, "load_from_string"):
        provider.load_from_string(css)
        return
    try:
        provider.load_from_data(css.encode())
    except TypeError:
        provider.load_from_data(css, -1)


def idle(fn, *args):
    """ run fn(*args) on the GTK main thread """
    def cb():
        try:
            fn(*args)
        except Exception:
            report_exception(*sys.exc_info())
        return False
    GLib.idle_add(cb)


def rgb_texture(w, h, data):
    return Gdk.MemoryTexture.new(w, h, Gdk.MemoryFormat.R8G8B8, GLib.Bytes.new(data), w * 3)


def label(text="", xalign=0.0, css=None, wrap=False, **kw):
    lbl = Gtk.Label(label=text, xalign=xalign, wrap=wrap, **kw)
    for c in (css or "").split():
        lbl.add_css_class(c)
    return lbl


def reset_button(tooltip):
    """ a "Reset" button with an undo arrow, for a section heading """
    b = Gtk.Button(tooltip_text=tooltip)
    content = Gtk.Box(spacing=6)
    content.append(Gtk.Image(icon_name="edit-undo-symbolic"))
    content.append(Gtk.Label(label="Reset"))
    b.set_child(content)
    return b


def icon_button(icon, tooltip, cb=None, flat=True):
    b = Gtk.Button(icon_name=icon, tooltip_text=tooltip, valign=Gtk.Align.CENTER)
    if flat:
        b.add_css_class("flat")
    if cb:
        b.connect("clicked", lambda *_: cb())
    return b


def spin(lo, hi, step, digits=0, value=None, cb=None, width=None):
    s = Gtk.SpinButton.new_with_range(lo, hi, step)
    s.set_digits(digits)
    if value is not None:
        s.set_value(value)
    if width:
        s.set_width_chars(width)
    if cb:
        s.connect("value-changed", lambda *_: cb())
    return s


def typing_in(widget):
    """ the text or number box `widget` is part of (the focus is on the text inside it), or None """
    owner = None
    while widget is not None and isinstance(widget, Gtk.Editable):
        owner, widget = widget, widget.get_parent()
    return owner


def blur_on_click(win):
    """ Every window does this: a click anywhere but the text or number box being typed in takes the
    focus from it, like on a web page, so the box takes what was typed and the keys work again. The focus
    goes where the click was: to the widget clicked, or the nearest one around it that can have it (the
    clip editor, whose keys then work), or else to nothing. Clicks inside the box itself are left alone. """
    def pressed(g, n, x, y):
        owner = typing_in(win.get_focus())
        if owner is None:
            return
        picked = win.pick(x, y, Gtk.PickFlags.DEFAULT)
        if picked is not None and (picked is owner or picked.is_ancestor(owner)):
            return
        target = picked
        # (not a scrolled area: it can have the focus only to scroll with keys)
        while target is not None and target is not win and not (
                target.get_focusable() and target.get_focus_on_click() and not isinstance(target, Gtk.ScrolledWindow)):
            target = target.get_parent()
        if target is None or target is win or not target.grab_focus():
            win.set_focus(None)
    click = Gtk.GestureClick(button=0)  # any button
    click.set_propagation_phase(Gtk.PropagationPhase.CAPTURE)  # before the widget clicked sees it
    click.connect("pressed", pressed)
    win.add_controller(click)


def dropdown(items, selected=0, cb=None):
    d = Gtk.DropDown.new_from_strings(items)
    d.set_selected(selected)
    if cb:
        d.connect("notify::selected", lambda *_: cb())
    return d


def set_picture_fit(pic, cover=True):
    if hasattr(pic, "set_content_fit"):
        pic.set_content_fit(Gtk.ContentFit.COVER if cover else Gtk.ContentFit.CONTAIN)
    else:
        pic.set_keep_aspect_ratio(True)


def launch_uri(uri, parent=None):
    try:
        Gio.AppInfo.launch_default_for_uri(uri, None)
    except Exception as e:
        message_dialog(parent, "Couldn't open it", "No application could open {}:\n{}".format(uri, e))


def show_in_folder(path, parent=None):
    """ open the folder with the file selected (falls back to just opening the folder) """
    uri = Gio.File.new_for_path(path).get_uri()

    def done(bus, res):
        try:
            bus.call_finish(res)
        except Exception:
            launch_uri(Gio.File.new_for_path(os.path.dirname(path)).get_uri(), parent)
    try:
        bus = Gio.bus_get_sync(Gio.BusType.SESSION, None)
        bus.call("org.freedesktop.FileManager1", "/org/freedesktop/FileManager1", "org.freedesktop.FileManager1",
                 "ShowItems", GLib.Variant("(ass)", ([uri], "")), None, Gio.DBusCallFlags.NONE, 3000, None, done)
    except Exception:
        launch_uri(Gio.File.new_for_path(os.path.dirname(path)).get_uri(), parent)


def pick_video(parent, title, cb, start=None):
    """ ask for one video file; cb(path), or cb(None) when cancelled """
    if hasattr(Gtk, "FileDialog"):
        dlg = Gtk.FileDialog(title=title, modal=True)
        f = Gtk.FileFilter()
        f.set_name("Videos")
        f.add_mime_type("video/*")
        filters = Gio.ListStore.new(Gtk.FileFilter)
        filters.append(f)
        dlg.set_filters(filters)
        if start:
            dlg.set_initial_folder(Gio.File.new_for_path(start))

        def done(d, res):
            try:
                g = d.open_finish(res)
            except GLib.Error:
                g = None
            cb(g.get_path() if g is not None else None)
        dlg.open(parent, None, done)
    else:
        dlg = Gtk.FileChooserNative.new(title, parent, Gtk.FileChooserAction.OPEN, "Open", "Cancel")

        def response(d, r):
            g = d.get_file() if r == Gtk.ResponseType.ACCEPT else None
            pick_video.keep.discard(d)
            cb(g.get_path() if g is not None else None)
        dlg.connect("response", response)
        pick_video.keep.add(dlg)  # a native dialog must be kept alive while it is open
        dlg.show()


pick_video.keep = set()


def message_dialog(parent, title, text, details=None, kind="error", buttons=None, on_response=None):
    """ a small dialog window; buttons are (label, response, style) with style None/'suggested'/'destructive' """
    win = Gtk.Window(title=title, modal=parent is not None, default_width=520, resizable=True)
    if parent is not None:
        win.set_transient_for(parent)
    outer = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=12, margin_top=18, margin_bottom=18,
                    margin_start=18, margin_end=18)
    head = Gtk.Box(spacing=14)
    icon = Gtk.Image.new_from_icon_name({"error": "dialog-error-symbolic", "warning": "dialog-warning-symbolic",
                                         "question": "dialog-question-symbolic"}.get(kind, "dialog-information-symbolic"))
    icon.set_pixel_size(36)
    icon.set_valign(Gtk.Align.START)
    head.append(icon)
    texts = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6, hexpand=True)
    t = label(wrap=True)
    t.set_markup("<b>{}</b>".format(GLib.markup_escape_text(title)))
    texts.append(t)
    body = label(text, wrap=True, selectable=True)
    body.set_max_width_chars(70)
    body.set_focusable(False)  # otherwise it opens with all its text selected
    texts.append(body)
    head.append(texts)
    outer.append(head)
    if details:
        exp = Gtk.Expander(label="Details")
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6)
        sw = Gtk.ScrolledWindow(min_content_height=160, max_content_height=360, propagate_natural_height=True)
        tv = Gtk.TextView(editable=False, monospace=True, wrap_mode=Gtk.WrapMode.WORD_CHAR)
        tv.get_buffer().set_text(details)
        sw.set_child(tv)
        box.append(sw)
        copy = Gtk.Button(label="Copy details", halign=Gtk.Align.START)
        copy.connect("clicked", lambda *_: win.get_clipboard().set_text(title + "\n" + text + "\n\n" + details))
        box.append(copy)
        exp.set_child(box)
        outer.append(exp)
    row = Gtk.Box(spacing=8, halign=Gtk.Align.END)
    responded = []

    def respond(rid):
        if responded:
            return
        responded.append(rid)
        win.destroy()
        if on_response:
            on_response(rid)
    default = None
    for text_, rid, style in (buttons or [("Close", "close", "suggested")]):
        b = Gtk.Button(label=text_)
        if style == "suggested":
            b.add_css_class("suggested-action")
            default = b
        elif style == "destructive":
            b.add_css_class("destructive-action")
        b.connect("clicked", lambda _b, rid=rid: respond(rid))
        row.append(b)
    outer.append(row)
    win.set_child(outer)
    win.connect("close-request", lambda *_: (respond(None), True)[1])
    keys = Gtk.EventControllerKey()
    keys.connect("key-pressed", lambda c, kv, kc, st: (respond(None), True)[1] if kv == Gdk.KEY_Escape else False)
    win.add_controller(keys)
    win.present()
    if default:
        default.grab_focus()
    return win


class ErrorCollector:
    """ shows unexpected exceptions in one dialog instead of a pile of them """
    def __init__(self, app):
        self.app = app
        self.dialog = None
        self.count = 0

    def __call__(self, summary, text):
        idle(self._show, summary, text)

    def _show(self, summary, text):
        self.count += 1
        if self.dialog is not None:
            return  # one is already open; the rest are in the log
        parent = self.app.get_active_window()
        msg = ("Something unexpected went wrong. Your clips are still there and you can keep working.\n\n"
               "{}\n\nThe details are also printed on the terminal, if it was started from one.".format(summary))
        self.dialog = message_dialog(parent, "Unexpected error", msg, text,
                                     on_response=lambda r: setattr(self, "dialog", None))


# ---------------------------------------------------------------- frame view (picture + crop editor)

class FrameView(Gtk.Widget):
    """ shows a frame (texture) or a playing video (paintable) with a crop rectangle on top.
    While an edge or corner is dragged or hovered, a magnifier shows the real pixels there. """
    HANDLE = 10  # how close (in screen px) the pointer must be to grab an edge
    LOUPE = 220
    LOUPE_ZOOM = 8  # screen px per source px in the magnifier

    def __init__(self):
        super().__init__()
        self.set_hexpand(True)
        self.set_vexpand(True)
        self.set_focusable(True)
        self.set_size_request(320, 200)
        self.add_css_class("frameview")
        self.src_w = self.src_h = 0
        self.sar = 1.0
        self.texture = None
        self.paintable = None
        self.paintable_orient = (0, False)  # textures arrive turned and mirrored; a playing video is done here
        self.paintable_natural = None  # (w, h) of the video before turning, in square pixels
        self.on_drag_end = None
        self._paintable_ids = []
        self.message = "Loading…"
        self.crop = None
        self.ratio = None  # locked display aspect ratio (w/h), or None
        self.output_size = None  # (w, h) of the output, to show how the crop will be fitted into it
        self.editable = True
        self.on_crop_changed = None
        self.hover = None
        self.pointer = None
        self.drag = None
        self.active = None  # edge the arrow keys move
        self.focus_edge = None  # edge whose number box (beside the picture) has the focus
        self.key_loupe_until = 0
        self.nearest = hasattr(Gtk.Snapshot, "append_scaled_texture")

        drag = Gtk.GestureDrag()
        drag.connect("drag-begin", self._drag_begin)
        drag.connect("drag-update", self._drag_update)
        drag.connect("drag-end", self._drag_end)
        self.add_controller(drag)
        motion = Gtk.EventControllerMotion()
        motion.connect("motion", self._motion)
        motion.connect("leave", self._leave)
        self.add_controller(motion)
        keys = Gtk.EventControllerKey()
        keys.connect("key-pressed", self._key)
        self.add_controller(keys)

    # ----- content

    def set_source(self, w, h, sar):
        self.src_w, self.src_h, self.sar = w, h, float(sar)
        self.queue_draw()

    def set_texture(self, texture):
        self._set_paintable(None)
        self.texture = texture
        self.queue_draw()

    def set_paintable(self, paintable):
        self._set_paintable(paintable)
        self.queue_draw()

    def _set_paintable(self, p):
        if self.paintable is not None:
            for i in self._paintable_ids:
                self.paintable.disconnect(i)
        self._paintable_ids = []
        self.paintable = p
        if p is not None:
            self._paintable_ids = [p.connect("invalidate-contents", lambda *_: self.queue_draw())]

    def set_crop(self, crop):
        self.crop = tuple(crop) if crop else None
        self.queue_draw()

    def set_focus_edge(self, edge, leaving=None):
        """ magnify `edge` ('n', 's', 'e', 'w') while its number box has the focus; None stops, unless
        `leaving` is given and another box has taken the focus since """
        if edge is None and leaving is not None and self.focus_edge != leaving:
            return
        self.focus_edge = edge
        self.queue_draw()

    def set_message(self, text):
        self.message = text
        self.queue_draw()

    # ----- geometry

    def _layout(self):
        """ (x, y, scale) of the picture in the widget, or None """
        W, H = self.get_width(), self.get_height()
        if not self.src_w or W < 20 or H < 20:
            return None
        m = 12
        dw = self.src_w * self.sar
        k = min((W - 2 * m) / dw, (H - 2 * m) / self.src_h)
        return (W - dw * k) / 2, (H - self.src_h * k) / 2, k

    def to_widget(self, sx, sy, L):
        ox, oy, k = L
        return ox + sx * self.sar * k, oy + sy * k

    def to_src(self, x, y, L, clamp=True):
        ox, oy, k = L
        sx, sy = (x - ox) / (self.sar * k), (y - oy) / k
        if clamp:
            sx, sy = min(max(sx, 0), self.src_w), min(max(sy, 0), self.src_h)
        return sx, sy

    def _edges(self, L):
        cx, cy, cw, ch = self.crop
        x0, y0 = self.to_widget(cx, cy, L)
        x1, y1 = self.to_widget(cx + cw, cy + ch, L)
        return x0, y0, x1, y1

    def _hit(self, x, y, L):
        """ what a press at (x, y) grabs: near an edge or corner, or anywhere outside the crop on that
        side, grabs those edges (to shrink or grow the crop); elsewhere inside, the whole crop """
        x0, y0, x1, y1 = self._edges(L)
        T = self.HANDLE

        def side(p, a, b, lo, hi):
            near_a, near_b = p < a + T, p > b - T
            if near_a and near_b:  # a crop narrower than two handles: take the closer edge
                return lo if abs(p - a) <= abs(p - b) else hi
            return lo if near_a else hi if near_b else ""
        return (side(y, y0, y1, "n", "s") + side(x, x0, x1, "w", "e")) or "move"

    def _near_edge(self, h, x, y, L):
        """ is the pointer close to the edges in h (so the magnifier is worth showing on hover)? """
        x0, y0, x1, y1 = self._edges(L)
        d = []
        if "w" in h or "e" in h:
            d.append(abs(x - (x0 if "w" in h else x1)))
        if "n" in h or "s" in h:
            d.append(abs(y - (y0 if "n" in h else y1)))
        return max(d) < 3 * self.HANDLE

    CURSORS = {"n": "ns-resize", "s": "ns-resize", "e": "ew-resize", "w": "ew-resize", "nw": "nwse-resize",
               "se": "nwse-resize", "ne": "nesw-resize", "sw": "nesw-resize", "move": "move"}

    # ----- input

    def _motion(self, ctrl, x, y):
        self.pointer = (x, y)
        L = self._layout()
        if L and self.crop and self.editable and self.drag is None:
            h = self._hit(x, y, L)
            self.set_cursor_from_name(self.CURSORS.get(h, "default"))
            self.hover = h if h != "move" else None
        self.queue_draw()

    def _leave(self, ctrl):
        self.pointer = None
        self.hover = None
        self.queue_draw()

    def _drag_begin(self, g, x, y):
        self.grab_focus()
        L = self._layout()
        if not L or not self.crop or not self.editable:
            g.set_state(Gtk.EventSequenceState.DENIED)
            return
        h = self._hit(x, y, L)
        self.drag = {"handle": h, "x0": x, "y0": y, "start": self.crop}
        if h != "move":
            self.active = h

    def _drag_update(self, g, dx, dy):
        L = self._layout()
        if not self.drag or not L:
            return
        d = self.drag
        self.pointer = (d["x0"] + dx, d["y0"] + dy)
        h = d["handle"]
        W, H = self.src_w, self.src_h
        ox, oy, k = L
        # the grabbed edges move by as much as the pointer did, wherever the press was
        ddx, ddy = dx / (self.sar * k), dy / k
        cx, cy, cw, ch = d["start"]
        if h == "move":
            nx = min(max(cx + ddx, 0), W - cw)
            ny = min(max(cy + ddy, 0), H - ch)
            l, t, r, b = nx, ny, nx + cw, ny + ch
        else:
            l, t, r, b = cx, cy, cx + cw, cy + ch
            if "w" in h:
                l = min(max(l + ddx, 0), r - MIN_CROP)
            if "e" in h:
                r = max(min(r + ddx, W), l + MIN_CROP)
            if "n" in h:
                t = min(max(t + ddy, 0), b - MIN_CROP)
            if "s" in h:
                b = max(min(b + ddy, H), t + MIN_CROP)
            if self.ratio:
                l, t, r, b = self._apply_ratio(h, (cx, cy, cx + cw, cy + ch), (l, t, r, b))
        self._commit(l, t, r, b)

    def _drag_end(self, g, dx, dy):
        if self.drag and self.drag["handle"] == "move" and abs(dx) < 4 and abs(dy) < 4:
            self.active = None  # a click inside: the arrow keys move the whole crop
        self.drag = None
        self.queue_draw()
        if self.on_drag_end:
            self.on_drag_end()

    def _ratio_corner(self, anchor, pt):
        """ a rectangle with the locked ratio from anchor towards pt, inside the frame """
        rs = self.ratio / self.sar
        ax, ay = anchor
        px, py = pt
        w, h = abs(px - ax), abs(py - ay)
        w = max(w, h * rs, MIN_CROP)
        h = w / rs
        maxw = (self.src_w - ax) if px >= ax else ax
        maxh = (self.src_h - ay) if py >= ay else ay
        s = min(1.0, maxw / w, maxh / h)
        w, h = w * s, h * s
        l = ax if px >= ax else ax - w
        t = ay if py >= ay else ay - h
        return l, t, l + w, t + h

    def _apply_ratio(self, h, old, new):
        rs = self.ratio / self.sar
        l, t, r, b = new
        W, H = self.src_w, self.src_h
        if h in ("e", "w"):
            cy = (old[1] + old[3]) / 2
            nh = min((r - l) / rs, 2 * min(cy, H - cy))
            w = nh * rs
            if h == "e":
                r = l + w
            else:
                l = r - w
            return l, cy - nh / 2, r, cy + nh / 2
        if h in ("n", "s"):
            cx = (old[0] + old[2]) / 2
            nw = min((b - t) * rs, 2 * min(cx, W - cx))
            hh = nw / rs
            if h == "s":
                b = t + hh
            else:
                t = b - hh
            return cx - nw / 2, t, cx + nw / 2, b
        anchor = (old[2] if "w" in h else old[0], old[3] if "n" in h else old[1])
        pt = (l if "w" in h else r, t if "n" in h else b)
        return self._ratio_corner(anchor, pt)

    def _commit(self, l, t, r, b):
        W, H = self.src_w, self.src_h
        x = int(round(min(max(l, 0), W - MIN_CROP)))
        y = int(round(min(max(t, 0), H - MIN_CROP)))
        w = int(round(min(max(r - l, MIN_CROP), W - x)))
        h = int(round(min(max(b - t, MIN_CROP), H - y)))
        crop = (x, y, w, h)
        if crop != self.crop:
            self.crop = crop
            if self.on_crop_changed:
                self.on_crop_changed(crop)
        self.queue_draw()

    def _key(self, ctrl, keyval, keycode, state):
        moves = {Gdk.KEY_Left: (-1, 0), Gdk.KEY_Right: (1, 0), Gdk.KEY_Up: (0, -1), Gdk.KEY_Down: (0, 1)}
        if keyval == Gdk.KEY_Escape and self.active:
            self.active = None
            self.queue_draw()
            return True
        if not self.crop or not self.editable or keyval not in moves:
            return False
        step = 10 if state & Gdk.ModifierType.SHIFT_MASK else 1
        dx, dy = (v * step for v in moves[keyval])
        x, y, w, h = self.crop
        l, t, r, b = x, y, x + w, y + h
        a = self.active
        if not a:
            l, r = l + dx, r + dx
            t, b = t + dy, b + dy
            if l < 0 or t < 0 or r > self.src_w or b > self.src_h:
                return True
        else:
            if "w" in a:
                l = min(max(l + dx, 0), r - MIN_CROP)
            if "e" in a:
                r = max(min(r + dx, self.src_w), l + MIN_CROP)
            if "n" in a:
                t = min(max(t + dy, 0), b - MIN_CROP)
            if "s" in a:
                b = max(min(b + dy, self.src_h), t + MIN_CROP)
        self.key_loupe_until = time.monotonic() + 1.5
        GLib.timeout_add(1600, lambda: self.queue_draw() and False)
        self._commit(l, t, r, b)
        return True

    # ----- drawing

    def _focus_point(self, L):
        """ the source pixel the magnifier should centre on, or None """
        if not self.crop or not self.editable:
            return None
        h = None
        if self.drag and self.drag["handle"] != "move":
            h = self.drag["handle"]
        elif self.drag is None and self.hover and self.pointer and self._near_edge(self.hover, *self.pointer, L):
            h = self.hover
        elif self.focus_edge:
            h = self.focus_edge
        elif self.active and time.monotonic() < self.key_loupe_until:
            h = self.active
        if not h:
            return None
        x, y, w, hh = self.crop
        # a number box beside the picture: look at the middle of its edge, wherever the pointer is
        typed = h == self.focus_edge and not self.drag and h != self.hover
        px, py = self.to_src(*self.pointer, L) if self.pointer and not typed else (x + w / 2, y + hh / 2)
        fx = x if "w" in h else x + w if "e" in h else min(max(px, x), x + w)
        fy = y if "n" in h else y + hh if "s" in h else min(max(py, y), y + hh)
        return fx, fy, h, typed

    def _draw_image(self, snap, rect, nearest=False):
        # a playing video wins once it has a frame; until then keep showing the still
        if self.paintable is not None and self.paintable.get_intrinsic_width() > 0:
            w, h = rect.get_width(), rect.get_height()
            turn, mirror = self.paintable_orient
            q, fine = turn_parts(turn)
            if fine and self.paintable_natural and self.src_w:
                k = w / self.src_w  # the box around the turned picture fills rect
                pw, ph = self.paintable_natural[0] * k, self.paintable_natural[1] * k
            else:
                pw, ph = (h, w) if q % 2 else (w, h)
            snap.save()
            snap.translate(P(rect.get_x() + w / 2, rect.get_y() + h / 2))
            if mirror:
                snap.scale(-1, 1)
            snap.rotate(turn % 360)
            snap.translate(P(-pw / 2, -ph / 2))
            self.paintable.snapshot(snap, pw, ph)
            snap.restore()
        elif self.texture is not None:
            if self.nearest:
                f = Gsk.ScalingFilter.NEAREST if nearest else Gsk.ScalingFilter.TRILINEAR
                snap.append_scaled_texture(self.texture, f, rect)
            else:
                snap.append_texture(self.texture, rect)

    def _text(self, snap, x, y, text, bg="rgba(0,0,0,0.65)"):
        layout = self.create_pango_layout(None)
        layout.set_markup("<small>{}</small>".format(GLib.markup_escape_text(text)), -1)
        tw, th = layout.get_pixel_size()
        snap.append_color(C(bg), R(x - 4, y - 2, tw + 8, th + 4))
        snap.save()
        snap.translate(P(x, y))
        snap.append_layout(layout, C("white"))
        snap.restore()
        return tw, th

    def _checker(self, snap, rect, tile=10):
        draw_checker(snap, rect, tile)

    def do_snapshot(self, snap):
        W, H = self.get_width(), self.get_height()
        self._checker(snap, R(0, 0, W, H))
        L = self._layout()
        if not L or (self.texture is None and self.paintable is None):
            if self.message:
                tw, th = self.create_pango_layout(self.message).get_pixel_size()
                self._text(snap, (W - tw) / 2, (H - th) / 2, self.message)
            return
        ox, oy, k = L
        iw, ih = self.src_w * self.sar * k, self.src_h * k
        if not self.crop:
            self._draw_image(snap, R(ox, oy, iw, ih))
        else:
            x0, y0 = self.to_widget(self.crop[0], self.crop[1], L)
            x1, y1 = self.to_widget(self.crop[0] + self.crop[2], self.crop[1] + self.crop[3], L)
            # what is cropped away shows faintly over the checkerboard; what is kept, in full
            snap.push_opacity(0.3)
            self._draw_image(snap, R(ox, oy, iw, ih))
            snap.pop()
            snap.push_clip(R(x0, y0, x1 - x0, y1 - y0))
            self._draw_image(snap, R(ox, oy, iw, ih))
            snap.pop()
        self.output_caption = None
        if self.crop and self.output_size:
            self._draw_output_frame(snap, x0, y0, x1, y1)
        if self.message:  # at the bottom, clear of the crop size label at the top
            self._text(snap, ox + 8, oy + ih - 24, self.message)
        if not self.crop:
            return
        if self.drag:  # rule of thirds while adjusting
            for i in (1, 2):
                gx = x0 + (x1 - x0) * i / 3
                gy = y0 + (y1 - y0) * i / 3
                snap.append_color(C("rgba(255,255,255,0.3)"), R(gx, y0, 1, y1 - y0))
                snap.append_color(C("rgba(255,255,255,0.3)"), R(x0, gy, x1 - x0, 1))
        self._outline(snap, x0, y0, x1, y1, highlight=(self.focus_edge if not self.hover else None) or self.active or self.hover)
        if self.editable:
            for hx, hy in ((x0, y0), (x1, y0), (x0, y1), (x1, y1), ((x0 + x1) / 2, y0), ((x0 + x1) / 2, y1),
                           (x0, (y0 + y1) / 2), (x1, (y0 + y1) / 2)):
                snap.append_color(C("black"), R(hx - 4, hy - 4, 8, 8))
                snap.append_color(C("white"), R(hx - 3, hy - 3, 6, 6))
        label_text = "{} × {}  at  {}, {}".format(self.crop[2], self.crop[3], self.crop[0], self.crop[1])
        self._text(snap, x0 + 6, max(y0 + 6, 6) if y0 + 30 < y1 else y1 + 6, label_text)
        if self.output_caption:
            cx, cy, caption = self.output_caption
            self._text(snap, cx, cy, caption, bg="rgba(53,132,228,0.85)")
        focus = self._focus_point(L)
        if focus:
            self._draw_loupe(snap, L, *focus)

    def _draw_output_frame(self, snap, x0, y0, x1, y1):
        """ how the crop will sit in the output: scaled to fit (never stretched), black bars filling the
        rest, and the output's edges in blue """
        ow, oh = self.output_size
        cw, ch = x1 - x0, y1 - y0
        if cw <= 0 or ch <= 0:
            return
        aspect = ow / oh
        fw, fh = (cw, cw / aspect) if cw / ch > aspect else (ch * aspect, ch)
        if fw - cw < 1 and fh - ch < 1:
            return  # it fills the output exactly
        fx0, fy0 = (x0 + x1 - fw) / 2, (y0 + y1 - fh) / 2
        fx1, fy1 = fx0 + fw, fy0 + fh
        snap.push_clip(R(0, 0, self.get_width(), self.get_height()))
        bars = C("rgba(0,0,0,0.8)")
        for r in ((fx0, fy0, fw, y0 - fy0), (fx0, y1, fw, fy1 - y1), (fx0, y0, x0 - fx0, ch), (x1, y0, fx1 - x1, ch)):
            if r[2] > 0.5 and r[3] > 0.5:
                snap.append_color(bars, R(*r))
        blue = C("#3584e4")
        for r in ((fx0, fy0, fw, 2), (fx0, fy1 - 2, fw, 2), (fx0, fy0, 2, fh), (fx1 - 2, fy0, 2, fh)):
            snap.append_color(blue, R(*r))
        snap.pop()
        # caption in the bar: at the bottom when the bars are above and below, at the left otherwise
        caption = "black bar in the {} × {} output".format(ow, oh)
        tw, th = self.create_pango_layout(caption).get_pixel_size()
        if fh - ch > fw - cw:
            cx, cy = (fx0 + fx1 - tw) / 2, min(fy1 - th - 8, self.get_height() - th - 6)
        else:
            cx, cy = max(fx0 + 8, 6), (y0 + y1 - th) / 2
        if cy > 0:  # drawn last, over the crop's handles
            self.output_caption = (cx, cy, caption)

    def _outline(self, snap, x0, y0, x1, y1, highlight=None):
        dark, light, hi = C("rgba(0,0,0,0.8)"), C("white"), C("#ffd400")
        for (rx, ry, rw, rh), edge in (((x0, y0, x1 - x0, 1), "n"), ((x0, y1 - 1, x1 - x0, 1), "s"),
                                       ((x0, y0, 1, y1 - y0), "w"), ((x1 - 1, y0, 1, y1 - y0), "e")):
            snap.append_color(dark, R(rx - 1, ry - 1, rw + 2, rh + 2))
            snap.append_color(hi if highlight and edge in highlight else light, R(rx, ry, rw, rh))

    def _draw_loupe(self, snap, L, fx, fy, handle, typed=False):
        W, H = self.get_width(), self.get_height()
        S = min(self.LOUPE, W / 2 - 24, H / 2 - 24)
        if S < 80:
            return
        wx, wy = self.to_widget(fx, fy, L)
        if typed:
            # the number is typed beside the picture, so nothing here is in the way: lay the magnifier
            # right over the edge it shows, as a magnifying glass would be
            lx = min(max(wx - S / 2, 12), W - S - 12)
            ly = min(max(wy - S / 2, 12), H - S - 12)
        else:
            # put the magnifier in the corner away from where you are working
            lx = 12 if wx > W / 2 else W - S - 12
            ly = 12 if wy > H / 2 else H - S - 12
        z = self.LOUPE_ZOOM
        zx, zy = z * self.sar, z
        snap.append_color(C("black"), R(lx - 2, ly - 2, S + 4, S + 4))
        draw_checker(snap, R(lx, ly, S, S), tile=8)
        snap.push_clip(R(lx, ly, S, S))
        ix, iy = lx + S / 2 - fx * zx, ly + S / 2 - fy * zy
        self._draw_image(snap, R(ix, iy, self.src_w * zx, self.src_h * zy), nearest=True)
        # pixel grid so single pixels can be counted
        grid = C("rgba(128,128,128,0.25)")
        first = math.floor(fx - S / 2 / zx)
        for i in range(int(S / zx) + 2):
            gx = ix + (first + i) * zx
            snap.append_color(grid, R(gx, ly, 1, S))
        first = math.floor(fy - S / 2 / zy)
        for i in range(int(S / zy) + 2):
            gy = iy + (first + i) * zy
            snap.append_color(grid, R(lx, gy, S, 1))
        # the crop edges, exactly on pixel boundaries
        cx, cy, cw, ch = self.crop
        x0, y0 = ix + cx * zx, iy + cy * zy
        x1, y1 = ix + (cx + cw) * zx, iy + (cy + ch) * zy
        shade = C("rgba(0,0,0,0.45)")
        snap.append_color(shade, R(lx, ly, S, max(0, y0 - ly)))
        snap.append_color(shade, R(lx, y1, S, max(0, ly + S - y1)))
        snap.append_color(shade, R(lx, y0, max(0, x0 - lx), y1 - y0))
        snap.append_color(shade, R(x1, y0, max(0, lx + S - x1), y1 - y0))
        self._outline(snap, x0, y0, x1, y1, highlight=handle)
        snap.pop()
        parts = []
        if "w" in handle:
            parts.append("left {}".format(cx))
        if "e" in handle:
            parts.append("right {}".format(cx + cw))
        if "n" in handle:
            parts.append("top {}".format(cy))
        if "s" in handle:
            parts.append("bottom {}".format(cy + ch))
        self._text(snap, lx + 6, ly + S - 22, "  ".join(parts) + "   ×{}".format(z))


# ---------------------------------------------------------------- timeline (scrubber + filmstrip)

class Timeline(Gtk.Widget):
    """ the clip's filmstrip with the kept part marked, and the scrubber: an outlined box to drag.
    Clicking elsewhere jumps there. While the pointer is over it, on_preview(t, x) is told the time
    and place it points at (or None, None when it leaves), for the enlarged frames either side.
    The start and end of the kept part are handles: a click selects one (its frames are previewed
    until it is let go, and the arrow keys move it a frame, Shift: 10), a drag moves it; either way
    on_trim("in" or "out", t) is told where it should go. """
    HANDLE = 8  # how close (in px) to a start or end line a press must be to take hold of it
    SLOP = 6    # how far a press on a handle must move before it drags: a click only selects
    CUT = 30    # px: the band a part cut off an end is squeezed into

    def __init__(self, on_seek, on_preview, on_trim):
        super().__init__()
        self.set_hexpand(True)
        self.set_size_request(200, 56)
        self.set_focusable(True)
        self.on_seek, self.on_preview, self.on_trim = on_seek, on_preview, on_trim
        self.fps = 30.0
        self.selected = None  # "in" or "out": the trim handle the arrow keys move
        self.selected_by = None  # "timeline", or "spin" while its number box has the focus
        self.handle_drag = None  # while pressing on a handle: {"x0": its line then, "moving": past SLOP}
        self.duration = 0.0
        self.position = 0.0
        self.trim_in = 0.0
        self.trim_out = None
        self.strip = {}
        self.aspect = 16 / 9
        self.hover_x = None
        self.drag_offset = None  # while dragging: from the pointer to the middle of the box
        self.frozen = None  # while a handle is dragged: the _layout() from when it began
        drag = Gtk.GestureDrag()
        drag.connect("drag-begin", self._drag_begin)
        drag.connect("drag-update", self._drag_update)
        drag.connect("drag-end", self._drag_end)
        self.add_controller(drag)
        motion = Gtk.EventControllerMotion()
        motion.connect("motion", self._motion)
        motion.connect("leave", self._leave)
        self.add_controller(motion)
        keys = Gtk.EventControllerKey()
        keys.connect("key-pressed", self._key)
        self.add_controller(keys)
        focus = Gtk.EventControllerFocus()
        focus.connect("leave", lambda *_: self.unselect(self.selected, by="timeline"))
        self.add_controller(focus)
        self.set_cursor_from_name("pointer")
        self.set_has_tooltip(True)
        self.connect("query-tooltip", self._tooltip)

    def _layout(self):
        """ where times go: (a, b, ka, kb, W). The kept part a..b is spread over ka..kb, inset by half the
        box from where it ends, so the box is always wholly inside the timeline and can be grabbed even
        at the start or end of the kept part. A part cut off an end is squeezed into a band of CUT px
        there (0..ka, kb..W), so trimming zooms in on what is kept. While a handle is dragged this stays
        as it was when the drag began, so the handle keeps up with the pointer. """
        W = self.get_width()
        if self.frozen is not None and self.frozen[-1] == W:
            return self.frozen
        m = self.box_half()
        a, b = self.trim_in, self._trim_t("out")
        band = min(self.CUT, W * 0.12)
        left = band if a > 0.001 else 0.0
        right = band if b < self.duration - 0.001 else 0.0
        return a, b, left + m, max(left + m + 1, W - right - m), W

    def _cut_bands(self):
        """ the bands the cut-off ends are squeezed into, from the end of the timeline to the kept part:
        [(x0, x1, seconds cut, "start" or "end")] """
        a, b, ka, kb, W = self._layout()
        m = self.box_half()
        bands = []
        if ka > m + 0.5:
            bands.append((0.0, ka, a, "start"))
        if W - kb > m + 0.5:
            bands.append((kb, W, self.duration - b, "end"))
        return bands

    def _x(self, t):
        if self.duration <= 0:
            return self.box_half()
        a, b, ka, kb, W = self._layout()
        if t < a:
            return ka * max(t, 0.0) / a if ka > self.box_half() + 0.5 else ka
        if t > b:
            rest = self.duration - b
            return kb + (W - kb) * min(t - b, rest) / rest if W - kb > self.box_half() + 0.5 else kb
        return ka + (t - a) / (b - a) * (kb - ka) if b > a else ka

    def _t(self, x):
        a, b, ka, kb, W = self._layout()
        if x < ka:
            return a * max(x, 0.0) / ka if ka > self.box_half() + 0.5 else a
        if x > kb:
            return b + (self.duration - b) * min(x - kb, W - kb) / (W - kb) if W - kb > self.box_half() + 0.5 else b
        return a + (x - ka) / max(1e-9, kb - ka) * (b - a)

    def box_half(self):
        return max(7, min(self.get_height() * self.aspect * 0.6, 90)) / 2

    def _box(self):
        px = self._x(self.position)
        return px - self.box_half(), px + self.box_half()

    def _trim_t(self, which):
        return self.trim_in if which == "in" else self.trim_out if self.trim_out is not None else self.duration

    def _trim_x(self, which):
        return self._x(self._trim_t(which))

    def _handle_at(self, x):
        """ the trim handle a press at x takes hold of, or None. Within reach of a line it wins over the
        scrubber, which can be grabbed anywhere else along its box. """
        d = {w: abs(x - self._trim_x(w)) for w in ("in", "out")}
        which = min(d, key=d.get)
        return which if d[which] <= self.HANDLE else None

    def select(self, which, by="timeline"):
        """ select a trim handle (None: none). While one is, the preview shows its frames. """
        self.selected_by = by if which else None
        if which == self.selected:
            return
        self.selected = which
        self._update_preview()
        self.queue_draw()

    def unselect(self, which, by):
        """ let go of the handle `by` selected, unless something else has selected one since """
        if which and self.selected == which and self.selected_by == by:
            self.select(None)

    def _update_preview(self):
        if self.selected:
            self.on_preview(self._trim_t(self.selected), self._trim_x(self.selected))
        elif self.hover_x is not None and self.drag_offset is None:
            self.on_preview(self._t(self.hover_x), self.hover_x)
        else:
            self.on_preview(None, None)

    def _move_handle(self, t):
        self.on_trim(self.selected, min(max(t, 0.0), self.duration))  # the preview follows in update

    def _key(self, ctrl, keyval, keycode, state):
        if not self.selected:
            return False
        if keyval == Gdk.KEY_Escape:
            self.select(None)
            return True
        if keyval not in (Gdk.KEY_Left, Gdk.KEY_Right):
            return False
        frames = (10 if state & Gdk.ModifierType.SHIFT_MASK else 1) * (-1 if keyval == Gdk.KEY_Left else 1)
        self._move_handle(self._trim_t(self.selected) + frames / self.fps)
        return True

    def _drag_begin(self, g, x, y):
        if self.duration <= 0:
            g.set_state(Gtk.EventSequenceState.DENIED)
            return
        self.grab_focus()
        which = self._handle_at(x)
        if which:
            self.select(which)
            self.frozen = self._layout()  # no zooming in or out under the pointer until it is let go
            self.handle_drag = {"x0": self._trim_x(which), "moving": False}
            self._update_cursor()
            return
        self.select(None)
        x0, x1 = self._box()
        # grabbing the box keeps it under the pointer; pressing elsewhere jumps there first
        self.drag_offset = (x0 + x1) / 2 - x if x0 <= x <= x1 else 0.0
        self._update_cursor()
        self._scrub(x)

    def _drag_update(self, g, dx, dy):
        if self.handle_drag is not None:
            # a small slip while clicking only selects the handle; a real drag moves it
            if not self.handle_drag["moving"] and abs(dx) < self.SLOP:
                return
            self.handle_drag["moving"] = True
            self._move_handle(self._t(self.handle_drag["x0"] + dx))
            return
        if self.drag_offset is None:
            return
        ok, sx, sy = g.get_start_point()
        self._scrub(sx + dx)

    def _drag_end(self, g, dx, dy):
        self.drag_offset = None
        self.handle_drag = None
        self.frozen = None  # now zoom in on the new kept part
        self._update_cursor()
        self._update_preview()
        self.queue_draw()

    def _tooltip(self, widget, x, y, keyboard, tooltip):
        for x0, x1, secs, end in self._cut_bands():
            if x0 <= x <= x1 and self.handle_drag is None:
                tooltip.set_text("{} cut off the {}, squeezed into this band. Drag the {} handle into it to "
                                 "keep some again, or use Reset beside Trim.".format(
                                     fmt_secs_short(secs, True), end, end))
                return True
        return False

    def _scrub(self, x):
        # the scrubber stays in the kept part (the trim handles move its ends)
        t = min(max(self._t(x + self.drag_offset), self.trim_in), self._trim_t("out"))
        self.on_seek(t, False)
        self.on_preview(t, self._x(t))

    def _motion(self, ctrl, x, y):
        self.hover_x = x
        self._update_cursor()
        if self.drag_offset is None and self.handle_drag is None:
            self._update_preview()
        self.queue_draw()

    def _leave(self, ctrl):
        self.hover_x = None
        if self.drag_offset is None and self.handle_drag is None:
            self._update_preview()
        self.queue_draw()

    def _update_cursor(self):
        x0, x1 = self._box()
        if self.handle_drag is not None or (self.hover_x is not None and self.drag_offset is None and
                                            self._handle_at(self.hover_x)):
            name = "ew-resize"
        elif self.drag_offset is not None:
            name = "grabbing"
        elif self.hover_x is not None and x0 <= self.hover_x <= x1:
            name = "grab"
        else:
            name = "pointer"
        self.set_cursor_from_name(name)

    def update(self, **kw):
        moved = self.selected and any(k in kw and kw[k] != getattr(self, k) for k in ("trim_in", "trim_out"))
        for k, v in kw.items():
            setattr(self, k, v)
        if moved:
            self._update_preview()
        self.queue_draw()

    def do_snapshot(self, snap):
        W, H = self.get_width(), self.get_height()
        snap.append_color(C("#111"), R(0, 0, W, H))
        if self.duration <= 0:
            return
        a, b, ka, kb, _ = self._layout()
        if self.strip:  # the filmstrip, over the part zoomed in on, from its start
            tile = max(8, H * self.aspect)
            frames = sorted(self.strip.values(), key=lambda f: f[0])
            times = [f[0] for f in frames]
            snap.push_clip(R(ka, 0, kb - ka, H))
            for i in range(int(math.ceil((kb - ka) / tile))):
                t = self._t(min(ka + (i + 0.5) * tile, kb))
                j = bisect.bisect_left(times, t)
                near = min((k for k in (j - 1, j) if 0 <= k < len(frames)), key=lambda k: abs(times[k] - t))
                snap.append_texture(frames[near][1], R(ka + i * tile, 0, tile, H))
            snap.pop()
        x_in = self._x(self.trim_in)
        x_out = self._x(self.trim_out if self.trim_out is not None else self.duration)
        shade = C("rgba(0,0,0,0.65)")
        snap.append_color(shade, R(0, 0, x_in, H))
        snap.append_color(shade, R(x_out, 0, W - x_out, H))
        for x0, x1, secs, end in self._cut_bands():  # what was cut off, squeezed: hatched, with its length
            self._draw_cut_band(snap, x0, x1, H, secs, end)
        snap.append_color(C("#ffd400"), R(x_in, 0, x_out - x_in, 2))
        snap.append_color(C("#ffd400"), R(x_in, H - 2, x_out - x_in, 2))
        x0, x1 = self._box()
        hovered = self._handle_at(self.hover_x) if self.hover_x is not None and self.drag_offset is None else None
        if self.hover_x is not None and self.drag_offset is None and not hovered and not x0 <= self.hover_x <= x1:
            snap.append_color(C("rgba(255,255,255,0.7)"), R(self.hover_x - 0.5, 0, 1, H))
        # the scrubber: an outlined box, its middle line on the current frame
        px = (x0 + x1) / 2
        snap.append_color(C("rgba(255,255,255,0.18)"), R(x0, 0, x1 - x0, H))
        for rx, ry, rw, rh in ((x0, 0, x1 - x0, 3), (x0, H - 3, x1 - x0, 3), (x0, 0, 3, H), (x1 - 3, 0, 3, H)):
            snap.append_color(C("black"), R(rx - 1, ry - 1, rw + 2, rh + 2))
        for rx, ry, rw, rh in ((x0, 0, x1 - x0, 3), (x0, H - 3, x1 - x0, 3), (x0, 0, 3, H), (x1 - 3, 0, 3, H)):
            snap.append_color(C("white"), R(rx, ry, rw, rh))
        snap.append_color(C("black"), R(px - 1.5, 3, 3, H - 6))
        snap.append_color(C("white"), R(px - 0.5, 3, 1, H - 6))
        # the start and end handles, over the scrubber so they can always be seen: a line with a grip
        # in its middle; wider when the pointer is on it, white while selected
        for which, lx in (("in", x_in), ("out", x_out - 3)):
            colour = C("white") if which == self.selected else C("#ffd400")
            wide = 2 if which in (self.selected, hovered) else 0
            gw, gh = 8 + 2 * wide, min(22, H - 8)
            gx, gy = lx + 1.5 - gw / 2, (H - gh) / 2
            snap.append_color(C("black"), R(lx - 1 - wide / 2, 0, 5 + wide, H))
            snap.append_color(colour, R(lx - wide / 2, 0, 3 + wide, H))
            snap.append_color(C("black"), R(gx - 1, gy - 1, gw + 2, gh + 2))
            snap.append_color(colour, R(gx, gy, gw, gh))
            for i in (-1, 1):  # two ridges on the grip
                snap.append_color(C("rgba(0,0,0,0.5)"), R(gx + gw / 2 + i * 1.5 - 0.5, gy + 5, 1, gh - 10))

    def _draw_cut_band(self, snap, x0, x1, H, secs, end):
        """ a band standing for a part cut off the start or end: diagonal stripes, a zigzag where it meets
        the kept part (the timeline is broken there: its scale changes), and how long the cut part is """
        w = x1 - x0
        snap.push_clip(R(x0, 0, w, H))
        snap.append_color(C("#1a1a1a"), R(x0, 0, w, H))
        snap.save()
        snap.translate(P(x0 + w / 2, H / 2))
        snap.rotate(45)
        reach = int(w + H)
        for k in range(-reach, reach, 7):
            snap.append_color(C("rgba(255,255,255,0.13)"), R(k, -reach, 2, 2 * reach))
        snap.restore()
        snap.pop()
        # the part nearest the kept part is under the scrubber when it is at that end: the zigzag and the
        # length go in the rest
        m = self.box_half()
        o0, o1 = (x0, x1 - m) if end == "start" else (x0 + m, x1)
        zx = o1 - 4 if end == "start" else o0 + 1
        step = 6
        for i, y in enumerate(range(0, int(H), step)):
            snap.append_color(C("#999"), R(zx + (0 if i % 2 == 0 else 3) * (1 if end == "start" else -1)
                                           + (0 if end == "start" else 3), y, 1.5, step))
        text = fmt_secs_short(secs)
        layout = self.create_pango_layout(None)
        layout.set_markup("<span size='x-small'>{}</span>".format(GLib.markup_escape_text(text)), -1)
        tw, th = layout.get_pixel_size()
        room = o1 - o0 - 6
        if tw + 4 <= room:
            tx = (o0 if end == "start" else o0 + 6) + (room - tw) / 2
            ty = 3
            snap.append_color(C("rgba(0,0,0,0.75)"), R(tx - 2, ty, tw + 4, th))
            snap.save()
            snap.translate(P(tx, ty))
            snap.append_layout(layout, C("#ddd"))
            snap.restore()


class ScrubPreview(Gtk.Widget):
    """ while the timeline is hovered or dragged: the frame under the pointer, large, between a strip
    of frames from the 3 s before it and a strip from the 3 s after it. It lies over the bottom of the
    picture, takes no clicks, and hides when the pointer leaves the timeline, so it never gets in the
    way of cropping. """
    SIDE = 3            # frames in each strip
    SPAN = 3.0          # seconds each strip covers
    MAX_HEIGHT = 420    # of the middle frame
    SIDE_SCALE = 0.4    # strip frames, relative to the middle one
    GAP, SEP = 3, 10    # between strip frames; between a strip and the middle frame
    MIDDLE_PX, SIDE_PX = 600, 240  # heights the frames are fetched at, so they are sharp on HiDPI too

    def __init__(self, timeline):
        super().__init__()
        self.set_can_target(False)  # the crop underneath still gets every click
        self.set_visible(False)
        self.timeline = timeline  # it sits just above this, centred on the pointer
        self.x = 0
        self.aspect = 16 / 9
        self.middle = None  # (texture, caption)
        self.before = []    # (texture, cut out?) oldest first; texture False: past the start of the clip
        self.after = []     # likewise; False: past the end

    def show_at(self, x, aspect, middle, before, after):
        self.x, self.aspect, self.middle, self.before, self.after = x, aspect, middle, before, after
        self.set_visible(True)
        self.queue_draw()

    def hide(self):
        self.middle = None
        self.set_visible(False)

    def _caption(self, snap, text, x, y, w, above):
        layout = self.create_pango_layout(None)
        layout.set_markup("<small>{}</small>".format(GLib.markup_escape_text(text)), -1)
        layout.set_ellipsize(Pango.EllipsizeMode.END)
        layout.set_width(int(max(10, w - 8) * Pango.SCALE))
        tw, th = layout.get_pixel_size()
        y = y - th - 3 if above else y
        snap.append_color(C("rgba(0,0,0,0.7)"), R(x + (w - tw) / 2 - 4, y, tw + 8, th + 2))
        snap.save()
        snap.translate(P(x + (w - tw) / 2, y + 1))
        snap.append_layout(layout, C("white"))
        snap.restore()
        return th

    @staticmethod
    def _frame(snap, texture, x, y, w, h, cut=False):
        if texture is False:  # nothing there: before the start or after the end of the clip
            line = C("rgba(255,255,255,0.25)")
            for r in (R(x, y, w, 1), R(x, y + h - 1, w, 1), R(x, y, 1, h), R(x + w - 1, y, 1, h)):
                snap.append_color(line, r)
            return
        snap.append_color(C("black"), R(x - 1, y - 1, w + 2, h + 2))
        draw_checker(snap, R(x, y, w, h), tile=8)
        if texture is not None:
            snap.append_texture(texture, R(x, y, w, h))
        if cut:  # trimmed away: shown dim, like on the timeline
            snap.append_color(C("rgba(0,0,0,0.6)"), R(x, y, w, h))

    def do_snapshot(self, snap):
        if self.middle is None:
            return
        W = self.get_width()
        px, bottom = self.x, self.get_height()
        try:
            where = self.timeline.translate_coordinates(self, self.x, 0)  # (x, y), or None
            if where:
                px, bottom = where[-2:]
        except Exception:
            pass
        a, n = self.aspect, max(len(self.before), len(self.after), 1)
        # as large as fits: the middle frame and both strips side by side, above the timeline
        room = W - 28 - 2 * self.SEP - 2 * (n - 1) * self.GAP
        hm = min(self.MAX_HEIGHT, 0.7 * bottom - 30, room / (a * (1 + 2 * n * self.SIDE_SCALE)))
        hm = max(hm, 20)
        hs = hm * self.SIDE_SCALE
        wm, ws = hm * a, hs * a
        strip = n * ws + (n - 1) * self.GAP
        total = 2 * strip + 2 * self.SEP + wm
        # centred on the pointer, but kept on screen
        x0 = min(max(px - total / 2, 14), W - 14 - total)
        x0 = max(x0, (W - total) / 2) if total > W - 28 else x0
        ym = bottom - 34 - hm
        ys = ym + hm - hs
        snap.append_color(C("rgba(30,30,30,0.9)"), R(x0 - 8, ym - 8, total + 16, hm + 34))

        xs = x0
        for texture, cut in self.before:
            self._frame(snap, texture, xs, ys, ws, hs, cut)
            xs += ws + self.GAP
        self._caption(snap, "\u2190 {:g} s before".format(self.SPAN), x0, ys, strip, above=True)

        xm = x0 + strip + self.SEP
        texture, caption = self.middle
        self._frame(snap, texture, xm, ym, wm, hm)
        for rx, ry, rw, rh in ((xm - 2, ym - 2, wm + 4, 2), (xm - 2, ym + hm, wm + 4, 2),
                               (xm - 2, ym, 2, hm), (xm + wm, ym, 2, hm)):
            snap.append_color(C("white"), R(rx, ry, rw, rh))
        self._caption(snap, caption, xm, ym + hm + 5, wm, above=False)

        xa = xm + wm + self.SEP
        xs = xa
        for texture, cut in self.after:
            self._frame(snap, texture, xs, ys, ws, hs, cut)
            xs += ws + self.GAP
        self._caption(snap, "{:g} s after \u2192".format(self.SPAN), xa, ys, strip, above=True)


# ---------------------------------------------------------------- clip editor window

def fit_to_screen(win, width, height, near=None):
    """ default size, shrunk to fit the monitor of `near` (or the first one) """
    try:
        display = Gdk.Display.get_default()
        surface = near.get_surface() if near is not None else None
        mon = display.get_monitor_at_surface(surface) if surface is not None else None
        if mon is None and display.get_monitors().get_n_items():
            mon = display.get_monitors().get_item(0)
        if mon is not None:
            g = mon.get_geometry()
            width, height = min(width, int(g.width * 0.92)), min(height, int(g.height * 0.85))
    except Exception:
        log("couldn't read the screen size", traceback.format_exc())
    win.set_default_size(width, height)


class ClipEditor(Gtk.Box):
    """ crop, trim, stabilize and mute one clip: the panel beside the list in the main window """
    STRIP_COUNT = 24

    def __init__(self, main, clip):
        super().__init__(orientation=Gtk.Orientation.VERTICAL, hexpand=True, vexpand=True)
        self.main, self.clip, self.app = main, clip, main.app
        self.caps = self.app.caps
        self.updating = False
        # carry on where you were last time this clip was shown
        self.position = clip.edit_position if clip.edit_position is not None else clip.trim_in
        end = min(clip.trim_out if clip.trim_out is not None else clip.duration, clip.duration)
        self.position = min(max(clip.trim_in, self.position), max(clip.trim_in, end - 0.001))  # in the kept part
        self.mode = "original"
        self.media = None
        self.media_path = None
        self.media_offset = 0.0  # clip time at the start of the playing file
        self.pending_play = None
        self.gen = 0
        self.scrub_timer = None
        self.stab_timer = None
        self.zoom_timer = None  # until the filmstrip of a changed trim is asked for
        self.frame_worker = LatestOnly("frames-{}".format(clip.id))
        self.shown_frame = None  # (source, time) of the current still

        left = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6, margin_top=6, margin_bottom=6,
                       margin_start=14, hexpand=True)  # clear of the divider's grab area
        self.banner = label("", css="vc-banner warning", wrap=True, visible=False)
        left.append(self.banner)
        self.view = FrameView()
        self.view.set_source(clip.vw, clip.vh, clip.vsar)
        self.view.paintable_orient = clip.orient
        self.view.paintable_natural = (clip.width * float(clip.sar), clip.height)
        self.view.on_crop_changed = self._crop_from_view
        self.view.on_drag_end = self._changed  # the output size, held while dragging, catches up
        left.append(self.view)
        # frames for the scrub preview: time (to 0.1 s) -> texture, the middle one large, the strips small
        self.middle_cache, self.strip_cache = {}, {}
        self.middle_wanted = self.strip_wanted = None
        self.preview_at = None
        self.middle_worker = LatestOnly("preview-{}".format(clip.id))
        self.preview_worker = LatestOnly("previews-{}".format(clip.id))
        self.timeline = Timeline(self._on_timeline, self._on_scrub_preview, self._on_trim_handle)
        self.scrub_preview = ScrubPreview(self.timeline)
        left.append(self.timeline)
        left.append(self._build_controls())
        top = Gtk.Box(spacing=8, margin_top=8, margin_start=8, margin_end=8)
        name = label(ellipsize=Pango.EllipsizeMode.MIDDLE, hexpand=True)
        name.set_markup("<b>{}</b>".format(GLib.markup_escape_text(clip.name)))
        name.set_tooltip_text(clip.path)
        top.append(name)
        top.append(self.mode_box)
        body = Gtk.Box(vexpand=True)
        body.append(left)
        # a fixed width, so the picture doesn't jump about when clicking from clip to clip
        side = Gtk.ScrolledWindow(hscrollbar_policy=Gtk.PolicyType.NEVER, hexpand=False)
        side.set_size_request(340, -1)
        side.add_css_class("scroll-shade")  # shaded at an edge with more settings past it
        side.set_child(self._build_sidebar())
        # the wheel scrolls the side bar, even over a number box: GTK would change the number under the
        # pointer instead (and take the focus) as it comes by. Once a box has the focus, it is its own.
        boxes, todo = [], [side.get_child()]
        while todo:
            w = todo.pop()
            if isinstance(w, Gtk.SpinButton):
                boxes.append(w)
                continue
            child = w.get_first_child()
            while child is not None:
                todo.append(child)
                child = child.get_next_sibling()
        for box in boxes:
            wheel = Gtk.EventControllerScroll(flags=Gtk.EventControllerScrollFlags.VERTICAL)
            wheel.set_propagation_phase(Gtk.PropagationPhase.CAPTURE)  # before the box's own
            wheel.connect("scroll", lambda c, dx, dy, b=box: self._scroll_side(side, b, c, dy))
            box.add_controller(wheel)
        body.append(side)
        # the scrub preview lies over the whole panel, the side bar too, so its frames can be large
        content = Gtk.Box(orientation=Gtk.Orientation.VERTICAL)
        content.append(top)
        content.append(body)
        overlay = Gtk.Overlay(hexpand=True, vexpand=True)
        overlay.set_child(content)
        overlay.add_overlay(self.scrub_preview)
        self.append(overlay)

        keys = Gtk.EventControllerKey()
        keys.connect("key-pressed", self._on_key)
        self.add_controller(keys)
        # a click on the panel takes the focus from a number box to the panel, so its keys work (blur_on_click)
        self.set_focusable(True)
        clip.listen(self._on_clip_event)

        if clip.thumb is not None:
            self.view.set_texture(clip.thumb)
        self._sync_from_clip()
        self._request_strip()
        self._request_zoomed_strip()
        self._show_frame()
        if clip.stab_on:
            self.app.request_stab(clip, priority=1)

    # ----- layout

    def _build_controls(self):
        row = Gtk.Box(spacing=4)
        c = self.clip
        self.play_btn = icon_button("media-playback-start-symbolic", "Play / pause (Space)", self.toggle_play, flat=False)
        for w in (icon_button("media-skip-backward-symbolic", "Go to start (Home)", lambda: self.seek(self.clip.trim_in)),
                  icon_button("go-previous-symbolic", "Previous frame (, or ←)", lambda: self.step(-1)),
                  self.play_btn,
                  icon_button("go-next-symbolic", "Next frame (. or →)", lambda: self.step(1)),
                  icon_button("media-skip-forward-symbolic", "Go to end (End)", lambda: self.seek(self._out()))):
            row.append(w)
        self.time_label = label("0:00.00", css="numeric", width_chars=17)
        self.time_label.set_margin_start(8)
        row.append(self.time_label)
        row.append(Gtk.Box(hexpand=True))
        set_in = Gtk.Button(label="Start here", tooltip_text="Start the clip at this frame (I)")
        set_in.connect("clicked", lambda *_: self.set_trim_in())
        set_out = Gtk.Button(label="End here", tooltip_text="End the clip at this frame (O)")
        set_out.connect("clicked", lambda *_: self.set_trim_out())
        row.append(set_in)
        row.append(set_out)
        # Original / Stabilized; it goes in the title bar
        box = self.mode_box = Gtk.Box()
        box.add_css_class("linked")
        self.mode_orig = Gtk.ToggleButton(label="Original", active=True,
                                          tooltip_text="Show the clip as recorded (full resolution)")
        self.mode_stab = Gtk.ToggleButton(label="Stabilized", group=self.mode_orig,
                                          tooltip_text="Show a low-resolution preview of the stabilized clip")
        self.mode_orig.connect("toggled", lambda b: b.get_active() and self.set_mode("original"))
        self.mode_stab.connect("toggled", lambda b: b.get_active() and self.set_mode("stabilized"))
        box.append(self.mode_orig)
        box.append(self.mode_stab)
        if c.is_image:
            for w in (row, box, self.timeline):
                w.set_visible(False)
        return row

    def _section(self, box, title, switch=None, beside=None, end=(), help=None):
        """ a section heading: a button right beside the title; at the far end other buttons, a switch,
        and a "?" that shows `help` (how to use the section) when hovered """
        head = Gtk.Box(spacing=8)
        head.add_css_class("section-head")  # the gap above is on the row, so a button beside centres on the text
        if self._sections:  # a line between one group of settings and the next
            box.append(Gtk.Separator(margin_top=12))
            head.add_css_class("divided")
        self._sections += 1
        head.append(label(title, css="section-title", valign=Gtk.Align.CENTER))
        if beside is not None:
            beside.set_valign(Gtk.Align.CENTER)
            head.append(beside)
        head.append(Gtk.Box(hexpand=True))
        for w in list(end) + ([switch] if switch is not None else []):
            w.set_valign(Gtk.Align.CENTER)
            head.append(w)
        if help:
            q = label("?", xalign=0.5, css="help-badge", valign=Gtk.Align.CENTER, tooltip_text=help)
            q.set_cursor_from_name("help")
            head.append(q)
        box.append(head)

    def _grid(self, box):
        g = Gtk.Grid(column_spacing=8, row_spacing=6)
        box.append(g)
        return g

    def _build_sidebar(self):
        c = self.clip
        self._sections = 0
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6, margin_start=12, margin_end=12,
                      margin_bottom=12, margin_top=6)
        info = "{} × {}{}  ·  {}".format(c.vw, c.vh, "" if c.vsar == 1 else " (non-square pixels)",
                                         "still image" if c.is_image else "{} fps · {}".format(
                                             fps_label(c.fps) if c.fps else "?", fmt_time(c.duration)))
        box.append(label(info, css="hint", wrap=True))

        # rotate and mirror, with a button in the heading that undoes them
        angle, mirror_h, mirror_v = c.view_turn
        self.orient_reset = reset_button("Undo turning and mirroring: as recorded")
        self.orient_reset.set_sensitive(bool(c.rotate) or c.hflip)
        self.orient_reset.connect("clicked", lambda *_: self.set_orientation(0, False, False))
        self._section(box, "Rotate and Mirror", beside=self.orient_reset)
        row = Gtk.Box(spacing=6)
        left_btn = Gtk.Button(icon_name="object-rotate-left-symbolic", tooltip_text="Turn 90° to the left")
        left_btn.connect("clicked", lambda *_: self.turn(-90))
        right_btn = Gtk.Button(icon_name="object-rotate-right-symbolic", tooltip_text="Turn 90° to the right")
        right_btn.connect("clicked", lambda *_: self.turn(90))
        self.angle_spin = spin(-180, 180, 1, digits=1, value=angle, cb=self._angle_changed, width=5)
        self.angle_spin.set_wrap(True)
        self.angle_spin.set_tooltip_text("How far the picture is turned, in degrees clockwise (negative: "
                                         "anticlockwise). Any angle works, e.g. 2.5 to straighten a horizon: "
                                         "the crop then keeps only picture, cutting off the corners.")
        flip_h = Gtk.ToggleButton(icon_name="object-flip-horizontal-symbolic", active=mirror_h,
                                  tooltip_text="Mirror left and right")
        flip_h.connect("toggled", lambda *_: self.mirror(True))
        flip_v = Gtk.ToggleButton(icon_name="object-flip-vertical-symbolic", active=mirror_v,
                                  tooltip_text="Mirror top and bottom")
        flip_v.connect("toggled", lambda *_: self.mirror(False))
        for w in (left_btn, right_btn, self.angle_spin, label("°", valign=Gtk.Align.CENTER)):
            row.append(w)
        row.append(Gtk.Box(hexpand=True))
        row.append(flip_h)
        row.append(flip_v)
        box.append(row)

        # crop, with a button in the heading that undoes it
        self.crop_reset = reset_button("Undo the crop: keep the whole frame")
        self.crop_reset.connect("clicked", lambda *_: self.set_crop(None))
        self.detect_btn = Gtk.Button(label="Auto-Crop", tooltip_text="Crop away bars of one even colour around "
                                     "the picture: black letterbox or pillarbox bars, a white frame, a coloured matte")
        self.detect_btn.connect("clicked", lambda *_: self._detect_crop())
        self._section(box, "Crop", beside=self.crop_reset, end=[self.detect_btn], help=(
            "Drag an edge or corner, or anywhere beside it, to shrink or grow the crop; drag inside to move it. "
            "A magnifier shows the real pixels at the edge. After clicking an edge the arrow keys move it 1 px "
            "(Shift: 10 px); after clicking inside they move the whole crop.\n\n"
            "The numbers are the pixels cut off each side; while one has the focus, the magnifier shows that edge."))
        # the pixels cut off each side, placed where that side is: top above, left on the left, and so on,
        # around what is kept. The side ones are upright (+ above −) so the three across fit the sidebar.
        cross = Gtk.Grid(column_spacing=6, row_spacing=6, halign=Gtk.Align.CENTER)
        self.crop_spins = []
        places = {"left": (0, 1), "right": (2, 1), "top": (1, 0), "bottom": (1, 2)}
        for side, limit in (("left", c.vw), ("right", c.vw), ("top", c.vh), ("bottom", c.vh)):
            s = spin(0, limit - MIN_CROP, 1, cb=self._crop_from_spins, width=4)
            s.set_tooltip_text("Pixels cut off the {} side".format(side))
            s.add_css_class("crop-spin")
            # while the box has the focus, the magnifier shows that edge of the crop
            focus = Gtk.EventControllerFocus()
            edge = {"left": "w", "right": "e", "top": "n", "bottom": "s"}[side]
            focus.connect("enter", lambda _c, e=edge: self.view.set_focus_edge(e))
            focus.connect("leave", lambda _c, e=edge: self.view.set_focus_edge(None, e))
            s.add_controller(focus)
            if side in ("left", "right"):
                s.set_orientation(Gtk.Orientation.VERTICAL)
                s.set_valign(Gtk.Align.CENTER)
            cross.attach(s, *places[side], 1, 1)
            self.crop_spins.append(s)
        kept = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, valign=Gtk.Align.FILL)
        kept.add_css_class("crop-kept")
        self.crop_result = label("", css="hint", xalign=0.5, justify=Gtk.Justification.CENTER, wrap=True,
                                 vexpand=True, valign=Gtk.Align.CENTER)
        kept.append(self.crop_result)
        cross.attach(kept, 1, 1, 1, 1)
        box.append(cross)
        g = self._grid(box)
        g.attach(label("Aspect"), 0, 0, 1, 1)
        self.ratio_names = ["Free", "Original", "Output size", "16:9", "9:16", "4:3", "3:4", "1:1"]
        self.ratio_dd = dropdown(self.ratio_names, cb=self._ratio_changed)
        self.ratio_dd.set_hexpand(True)
        g.attach(self.ratio_dd, 1, 0, 1, 1)
        self.fit_label = label("", css="hint", wrap=True)
        g.attach(self.fit_label, 0, 1, 2, 1)

        # trim / duration
        if c.is_image:
            self._section(box, "Duration")
            g = self._grid(box)
            self.image_dur = spin(0.1, 3600, 0.5, 1, c.image_duration, self._image_duration_changed, 6)
            g.attach(label("Seconds"), 0, 0, 1, 1)
            g.attach(self.image_dur, 1, 0, 1, 1)
        else:
            # trim, with a button in the heading that undoes it
            self.trim_reset = reset_button("Undo the trim: keep the whole clip")
            self.trim_reset.connect("clicked", lambda *_: self.clear_trim())
            self._section(box, "Trim", beside=self.trim_reset)
            g = self._grid(box)
            frame = 1 / float(c.fps or 30)  # + and - move a frame; a typed time goes to the nearest frame
            self.trim_in_spin = spin(0, c.duration, frame, 2, cb=self._trim_from_spins, width=8)
            self.trim_out_spin = spin(0, c.duration, frame, 2, cb=self._trim_from_spins, width=8)
            for s, which in ((self.trim_in_spin, "in"), (self.trim_out_spin, "out")):
                s.set_snap_to_ticks(True)
                focus = Gtk.EventControllerFocus()  # while one has the focus, the preview shows its frames
                focus.connect("enter", lambda _c, w=which: self.timeline.select(w, by="spin"))
                focus.connect("leave", lambda _c, w=which: self.timeline.unselect(w, by="spin"))
                s.add_controller(focus)
            g.attach(label("Start (s)"), 0, 0, 1, 1)
            g.attach(self.trim_in_spin, 1, 0, 1, 1)
            g.attach(label("End (s)"), 0, 1, 1, 1)
            g.attach(self.trim_out_spin, 1, 1, 1, 1)
            self.trim_label = label("", css="hint")
            box.append(self.trim_label)
            split = Gtk.Button(label="Split at scene cuts…", halign=Gtk.Align.START,
                               tooltip_text="Find the cuts in this video and save the pieces as separate videos")
            split.connect("clicked", lambda *_: self.main.choose_split(self.clip.path))
            box.append(split)

        # stabilization
        method = self.caps.stab_method
        self.stab_switch = Gtk.Switch(sensitive=method is not None and not c.is_image)
        self.stab_switch.connect("notify::active", lambda *_: self._stab_changed(analysis=True))
        if not c.is_image:
            self._section(box, "Stabilize", self.stab_switch)
            if method == "vidstab":
                box.append(label("Two passes like OpenShot: track the camera's motion, then smooth its path and "
                                 "move each frame to match.", css="hint", wrap=True))
            elif method == "deshake":
                box.append(label("Using ffmpeg's basic deshake filter, because this ffmpeg has no vid.stab.\n"
                                 + install_hint("vidstab"), css="hint", wrap=True, selectable=True))
            else:
                box.append(label("Not available: this ffmpeg has neither vid.stab nor deshake.\n"
                                 + install_hint("vidstab"), css="hint", wrap=True, selectable=True))
            g = self._grid(box)
            st = c.stab
            self.smooth_spin = spin(1, 100, 1, value=st['smoothing'], width=5,
                                    cb=lambda: self._stab_changed())
            self.smooth_spin.set_tooltip_text("Frames before and after used to smooth the camera path. "
                                              "Higher = steadier, but slow pans lag more.")
            self.zoom_modes = ["auto", "adaptive", "none"]
            self.zoom_dd = dropdown(["Zoom to hide edges", "Adaptive zoom", "No zoom"],
                                    self.zoom_modes.index(st['zoom_mode']), cb=lambda: self._stab_changed())
            self.extra_zoom = spin(-20, 50, 1, value=st['zoom'], width=5, cb=lambda: self._stab_changed())
            self.edges_dd = dropdown(["Fill with previous frame", "Black"], 0 if st['edges'] == 'keep' else 1,
                                     cb=lambda: self._stab_changed())
            self.shaky_spin = spin(1, 10, 1, value=st['shakiness'], width=5, cb=lambda: self._stab_changed(True))
            self.accuracy_spin = spin(1, 15, 1, value=st['accuracy'], width=5, cb=lambda: self._stab_changed(True))
            rows = [("Smoothing", self.smooth_spin), ("Zoom", self.zoom_dd), ("Extra zoom %", self.extra_zoom),
                    ("Edges", self.edges_dd), ("Shakiness", self.shaky_spin), ("Accuracy", self.accuracy_spin)]
            if method == "deshake":
                rows = [("Edges", self.edges_dd)]
            self.stab_controls = [w for _, w in rows]
            for i, (name, w) in enumerate(rows):
                g.attach(label(name), 0, i, 1, 1)
                g.attach(w, 1, i, 1, 1)
            self.stab_status = label("", css="hint", wrap=True)
            box.append(self.stab_status)
            self.stab_bar = Gtk.ProgressBar(visible=False)
            box.append(self.stab_bar)

        # audio
        self.mute_switch = Gtk.Switch(sensitive=c.has_audio)
        self.mute_switch.connect("notify::active", lambda *_: self._mute_changed())
        self._section(box, "Mute this clip", self.mute_switch)
        if not c.has_audio:
            box.append(label("This clip has no sound.", css="hint"))

        return box

    # ----- keeping the widgets in step with the clip

    def _sync_from_clip(self):
        c = self.clip
        self.updating = True
        try:
            crop = c.crop or (0, 0, c.vw, c.vh)
            x, y, w, h = crop
            for s, v in zip(self.crop_spins, (x, c.vw - x - w, y, c.vh - y - h)):
                s.set_value(v)
            dw, dh = c.display_size
            self.crop_result.set_text("Crop to\n{} × {}{}".format(w, h, "" if c.vsar == 1 else
                                                                "\nshown as {} × {}".format(dw, dh)))
            self.crop_reset.set_sensitive(crop != (0, 0, c.vw, c.vh))
            self.view.set_crop(crop)
            self._update_fit()
            self.mute_switch.set_active(c.muted)
            if not c.is_image:
                self.trim_in_spin.set_value(c.trim_in)
                self.trim_out_spin.set_value(self._out())
                self.trim_reset.set_sensitive(c.trim_in > 0 or c.trim_out is not None)
                self.trim_label.set_text("Clip length {}".format(fmt_time(c.effective_duration)))
                self.stab_switch.set_active(c.stab['enabled'])
                for w in self.stab_controls:
                    w.set_sensitive(c.stab['enabled'])
                self._update_stab_status()
                self.mode_stab.set_sensitive(c.stab_on and self.caps.stab_method is not None)
                if not c.stab_on and self.mode == "stabilized":
                    self.mode_orig.set_active(True)
            self.timeline.update(duration=c.duration, trim_in=c.trim_in, trim_out=c.trim_out, position=self.position,
                                 aspect=c.vw * float(c.vsar) / c.vh, strip=c.strip,
                                 fps=float(c.fps or 30))
            self._update_time()
        finally:
            self.updating = False

    def _update_stab_status(self):
        c = self.clip
        bar_visible = False
        if not c.stab_on:
            text = ""
        elif c.stab_state == 'analyzing':
            text = "Analyzing camera motion…"
            bar_visible = True
            self.stab_bar.set_fraction(c.stab_progress)
        elif c.stab_state == 'error':
            text = "Analysis failed: {}".format(c.stab_error)
        elif self.mode == "stabilized" and c.proxy_state == 'rendering':
            text = "Making the stabilized preview…"
            bar_visible = True
            self.stab_bar.set_fraction(c.proxy_progress)
        elif c.stab_state == 'ready':
            text = ("Showing the stabilized preview (lower resolution)." if self.mode == "stabilized"
                    else "Ready. Use “Stabilized” below the picture to preview it.")
        else:
            text = ""
        self.stab_status.set_text(text)
        self.stab_bar.set_visible(bar_visible)
        if self.mode == "stabilized" and c.proxy_state != 'ready':
            self.view.set_message(
                "Analyzing camera motion… {}%".format(int(c.stab_progress * 100)) if c.stab_state == 'analyzing'
                else "Preparing stabilized preview… {}%".format(int(c.proxy_progress * 100))
                if c.proxy_state == 'rendering' else "Stabilized preview failed; see the log."
                if c.proxy_state == 'error' or c.stab_state == 'error' else self.view.message)

    def _on_clip_event(self, clip, what):
        if what == "strip":
            self.timeline.update(strip=clip.strip)
        elif what == "stab":
            if not self.clip.is_image:
                self._update_stab_status()
            if self.mode == "stabilized":
                self._ensure_proxy()
        elif what == "proxy":
            self._update_stab_status()
            if self.mode == "stabilized" and clip.proxy_state == 'ready':
                self._drop_media()
                self._show_frame(force=True)
        elif what == "thumb" and self.view.texture is None and self.view.paintable is None:
            self.view.set_texture(clip.thumb)

    def _changed(self):
        self.clip.emit("edit")

    # ----- crop

    def turn(self, degrees):
        """ turn the clip as you see it; the crop turns with the picture """
        angle, h, v = self.clip.view_turn
        self.set_orientation(angle + degrees, h, v)

    def mirror(self, horizontal):
        """ mirror the clip as you see it; the crop is mirrored with the picture. Mirroring a picture
        turned one way gives one turned the other way. """
        if self.updating:
            return
        angle, h, v = self.clip.view_turn
        self.set_orientation(-angle, not h if horizontal else h, v if horizontal else not v)

    def _angle_changed(self):
        if self.updating:
            return
        angle, h, v = self.clip.view_turn
        self.set_orientation(self.angle_spin.get_value(), h, v)

    def set_orientation(self, angle, h, v):
        """ turn and mirror the clip (as view_turn has it). A quarter turn or a mirror takes the crop with
        the picture; another angle crops to the picture inside the box around it, and back to a quarter
        turn the whole frame is kept. """
        c = self.clip
        r, hflip = Clip.stored_turn(angle, h, v)
        if (r, hflip, v) == (c.rotate, c.hflip, c.mirror_v):
            return
        crop = c.crop
        d = r - c.rotate
        if turn_parts(r)[1] != turn_parts(c.rotate)[1]:
            crop = None
        elif crop:
            # what happens to the picture as you see it: a quarter turn by d (the other way when it
            # stays mirrored) and a mirror, before or after, when the mirroring changes
            d = int(round(d)) % 360
            steps = ([("turn", d)] if not c.hflip and not hflip else [("turn", -d)] if c.hflip and hflip else
                     [("turn", d), ("mirror", 0)] if hflip else [("mirror", 0), ("turn", d)])
            w, hh = c.vw, c.vh
            for what, deg in steps:
                if what == "mirror":
                    crop = mirror_rect(crop, w, hh, True)
                elif deg % 360:
                    crop = rotate_rect(crop, w, hh, deg % 360)
                    if deg % 180:
                        w, hh = hh, w
        c.rotate, c.hflip, c.mirror_v = r, hflip, v
        c.crop = crop if crop is not None or not turn_parts(r)[1] else \
            straight_crop(square_width(c.width, c.sar), c.height, r)
        self._orientation_changed()

    def _orientation_changed(self):
        c = self.clip
        c.strip, c.strip_requested = {}, set()  # the filmstrip is made again, turned or mirrored
        c.edit_position = self.position
        self._changed()
        GLib.idle_add(lambda: (self.main.show_panel(c), False)[1])  # sizes changed everywhere: rebuild

    def set_crop(self, crop):
        """ the whole frame is stored as "no crop" """
        crop = tuple(int(round(v)) for v in crop) if crop else None
        self.clip.crop = None if crop == (0, 0, self.clip.vw, self.clip.vh) else crop
        self._sync_from_clip()
        self._changed()

    def _crop_from_view(self, crop):
        self.set_crop(crop)

    def _crop_from_spins(self):
        if self.updating:
            return
        c = self.clip
        left, right, top, bottom = (int(s.get_value()) for s in self.crop_spins)
        # never cut so much from both sides that less than MIN_CROP pixels are left
        right = min(right, c.vw - MIN_CROP - left)
        bottom = min(bottom, c.vh - MIN_CROP - top)
        self.set_crop((left, top, c.vw - left - right, c.vh - top - bottom))

    def _ratio_value(self):
        c = self.clip
        name = self.ratio_names[self.ratio_dd.get_selected()]
        if name == "Free":
            return None
        if name == "Original":
            return c.vw * float(c.vsar) / c.vh
        if name == "Output size":
            w, h = self.main.output_size()
            return w / h
        a, b = name.split(":")
        return int(a) / int(b)

    def _ratio_changed(self):
        ratio = self._ratio_value()
        self.view.ratio = ratio
        c = self.clip
        if ratio is None:
            return
        # fit the largest rectangle of that shape inside the current crop, centred
        x, y, w, h = c.crop or (0, 0, c.vw, c.vh)
        rs = ratio / float(c.vsar)
        nw, nh = (w, w / rs) if w / rs <= h else (h * rs, h)
        self.set_crop((x + (w - nw) / 2, y + (h - nh) / 2, nw, nh))

    def _detect_crop(self):
        self.detect_btn.set_sensitive(False)
        self.detect_btn.set_label("Looking…")
        clip, caps = self.clip, self.caps

        def work(job):
            try:
                found, err = detect_crop(caps, clip, job), None
            except UserError as e:
                found, err = None, e
            idle(done, found, err)

        def done(found, err):
            self.detect_btn.set_sensitive(True)
            self.detect_btn.set_label("Auto-Crop")
            if err:
                message_dialog(self.main, "Couldn't look for borders", str(err), err.details)
            elif not found or found == (0, 0, clip.vw, clip.vh):
                message_dialog(self.main, "No borders found", "The picture already fills the whole frame.",
                               kind="info")
            else:
                self.set_crop(found)
        self.app.light.submit(work, priority=0, name="cropdetect")

    # ----- trim

    def _out(self):
        return self.clip.trim_out if self.clip.trim_out is not None else self.clip.duration

    def _trim_from_spins(self):
        if self.updating:
            return
        a, b = self.trim_in_spin.get_value(), self.trim_out_spin.get_value()
        self._set_trim(a, b)

    def _set_trim(self, a, b):
        c = self.clip
        a = min(max(0.0, a), c.duration)
        b = min(max(0.0, b), c.duration)
        if b - a < 0.05:
            self._sync_from_clip()
            self.trim_label.set_text("Not changed: the start must be before the end.")
            return
        c.trim_in = 0.0 if a < 0.005 else a
        c.trim_out = None if b > c.duration - 0.005 else b
        self._sync_from_clip()
        lo, hi = self._kept_bounds()
        if not lo <= self.position <= hi:
            self.seek(self.position)  # the playhead stays in the kept part
        self._changed()
        if c.stab_on:
            self._schedule_stab()
        if self.zoom_timer:
            GLib.source_remove(self.zoom_timer)
        self.zoom_timer = GLib.timeout_add(500, self._request_zoomed_strip)

    def _on_trim_handle(self, which, t):
        """ a trim handle on the timeline was dragged or nudged to t: it stops short of the other """
        if which == "in":
            self._set_trim(min(t, self._out() - 0.05), self._out())
        else:
            self._set_trim(self.clip.trim_in, max(t, self.clip.trim_in + 0.05))

    def set_trim_in(self):
        # starting after the current end keeps everything from here to the end of the clip
        end = self._out() if self.position < self._out() - 0.05 else self.clip.duration
        self._set_trim(self.position, end)

    def set_trim_out(self):
        # ending before the current start keeps everything from the beginning up to here
        start = self.clip.trim_in if self.position > self.clip.trim_in + 0.05 else 0.0
        self._set_trim(start, self.position)

    def clear_trim(self):
        self._set_trim(0, self.clip.duration)

    def _image_duration_changed(self):
        self.clip.image_duration = self.image_dur.get_value()
        self._changed()

    # ----- stabilization

    def _stab_changed(self, analysis=False):
        if self.updating:
            return
        c = self.clip
        st = c.stab
        st['enabled'] = self.stab_switch.get_active()
        st['smoothing'] = int(self.smooth_spin.get_value())
        st['zoom_mode'] = self.zoom_modes[self.zoom_dd.get_selected()]
        st['zoom'] = int(self.extra_zoom.get_value())
        st['edges'] = 'keep' if self.edges_dd.get_selected() == 0 else 'black'
        st['shakiness'] = int(self.shaky_spin.get_value())
        st['accuracy'] = int(self.accuracy_spin.get_value())
        self._sync_from_clip()
        self._changed()
        self._schedule_stab()

    def _schedule_stab(self):
        """ wait until the values stop changing before starting new work """
        if self.stab_timer:
            GLib.source_remove(self.stab_timer)
        self.stab_timer = GLib.timeout_add(600, self._stab_settled)

    def _stab_settled(self):
        self.stab_timer = None
        c = self.clip
        if c.stab_on:
            self.app.request_stab(c, priority=1)
            if self.mode == "stabilized":
                self._ensure_proxy()
        else:
            self.app.cancel_stab(c)
        return False

    def _ensure_proxy(self):
        """ make sure the stabilized preview exists or is on its way """
        self.app.request_proxy(self.clip)
        if self.clip.proxy_state != 'ready' and self.media is not None and self.media_path != self.clip.path:
            self._drop_media()  # it was playing an out-of-date preview
        self._update_stab_status()

    def set_mode(self, mode):
        if mode == self.mode:
            return
        self.mode = mode
        self._drop_media()
        if mode == "stabilized":
            self._ensure_proxy()
        self.view.set_message("" if mode == "original" else self.view.message)
        self._show_frame(force=True)

    # ----- audio

    def _mute_changed(self):
        if self.updating:
            return
        self.clip.muted = self.mute_switch.get_active()
        self.update_mute()
        self._changed()

    # ----- position, frames and playback

    def _update_time(self):
        self.time_label.set_text("{} / {}".format(fmt_time(self.position), fmt_time(self.clip.duration)))

    def _on_timeline(self, t, final):
        self.seek(t)

    def _on_scrub_preview(self, t, x):
        """ show (or hide, when t is None) the frame at t enlarged, between strips of frames from the
        3 s before and after it """
        c = self.clip
        if t is None or c.is_image:
            self.preview_at = None
            self.middle_wanted = self.strip_wanted = None
            self.scrub_preview.hide()
            return
        self.preview_at = (t, x)
        end = max(0.0, c.duration - 0.05)
        out = self._out()

        def nearest_strip(tt):  # the filmstrip picture, until the real frame arrives
            return c.strip[min(c.strip, key=lambda i: abs(c.strip[i][0] - tt))][1] if c.strip else None

        mkey = round(min(t, end) * 10) / 10
        middle = self.middle_cache.get(mkey) or self.strip_cache.get(mkey) or nearest_strip(t)
        caption = fmt_time(t) + ("" if c.trim_in <= t <= out else " \u00b7 cut")
        # the strip frames sit on a half-second grid, so small pointer moves reuse them
        n = ScrubPreview.SIDE
        step = ScrubPreview.SPAN / n
        g = round(t * 2) / 2
        wanted = []

        def slot(tt):
            if tt < -0.01 or tt > c.duration + 0.01:
                return False, False
            key = round(min(max(tt, 0.0), end) * 10) / 10
            texture = self.strip_cache.get(key)
            if texture is None:
                wanted.append(key)
                texture = nearest_strip(tt)
            return texture, not c.trim_in - 0.01 <= tt <= out + 0.01

        before = [slot(g - k * step) for k in range(n, 0, -1)]
        after = [slot(g + k * step) for k in range(1, n + 1)]
        self.scrub_preview.show_at(x, c.vw * float(c.vsar) / c.vh, (middle, caption), before, after)

        if mkey not in self.middle_cache and mkey != self.middle_wanted:
            self.middle_wanted = mkey
            self._fetch_previews(self.middle_worker, [mkey], ScrubPreview.MIDDLE_PX, self.middle_cache, 12)
        wanted.sort(key=lambda k: abs(k - t))  # the nearest first
        if not wanted:
            self.strip_wanted = None
        elif wanted != self.strip_wanted:
            self.strip_wanted = wanted
            self._fetch_previews(self.preview_worker, wanted, ScrubPreview.SIDE_PX, self.strip_cache, 80)

    def _fetch_previews(self, worker, keys, th, cache, limit):
        c, caps, orient = self.clip, self.caps, self.clip.orient
        tw = max(2, int(th * c.vw * float(c.vsar) / c.vh))
        superseded = (lambda: self.middle_wanted != keys[0]) if cache is self.middle_cache else \
            (lambda: self.strip_wanted is not keys)

        def fetch():
            for key in keys:
                if superseded():  # the pointer has moved on
                    return
                if key in cache:
                    continue
                try:
                    data = extract_rgb(caps, c.path, c.video_index, key, tw, th, Job(), orient=orient,
                                       color=c.color)
                except UserError:
                    continue
                idle(self._preview_ready, cache, limit, key, tw, th, data, orient)
        worker.request(fetch)

    def _preview_ready(self, cache, limit, key, tw, th, data, orient):
        if orient != self.clip.orient:
            return
        cache[key] = rgb_texture(tw, th, data)
        if cache is self.middle_cache and self.middle_wanted == key:
            self.middle_wanted = None
        while len(cache) > limit:  # forget the oldest
            cache.pop(next(iter(cache)))
        if self.preview_at is not None:
            self._on_scrub_preview(*self.preview_at)

    def step(self, frames):
        fps = float(self.clip.fps or 30)
        self.seek(self.position + frames / fps)

    def _kept_bounds(self):
        """ where the playhead can be: in the kept part, up to just before its end """
        c = self.clip
        return c.trim_in, max(c.trim_in, min(self._out(), c.duration) - 0.001)

    def seek(self, t):
        c = self.clip
        lo, hi = self._kept_bounds()
        self.position = min(max(lo, t), hi)
        self.timeline.update(position=self.position)
        self._update_time()
        if self.media is not None and self.media.get_playing():
            self.media.seek(self._media_us(self.position))
            return
        if self._media_starting():
            self.pending_play = self.position  # it starts from here once it is ready
            return
        # show the nearest filmstrip picture at once, then the exact frame
        if c.strip and self.view.paintable is None and self.mode == "original":
            idx = min(c.strip, key=lambda i: abs(c.strip[i][0] - self.position))
            if self.view.texture is None or self.view.texture.get_width() <= c.strip[idx][1].get_width():
                self.view.set_texture(c.strip[idx][1])
        if self.scrub_timer:
            GLib.source_remove(self.scrub_timer)
        self.scrub_timer = GLib.timeout_add(40, self._scrub_fire)

    def _scrub_fire(self):
        self.scrub_timer = None
        self._show_frame()
        return False

    def _frame_source(self):
        """ (path, stream index, width, height, clip time at its start) to take still frames from """
        c = self.clip
        if self.mode == "stabilized":
            if c.proxy_state != 'ready':
                return None
            p = c.proxy  # made without the turn; it is turned as frames are taken from it
            w, h = rotated_size(p['width'], p['height'], c.rotate)
            return p['path'], 0, w, h, p['start']
        w, h = frame_size(c.vw, c.vh, MAX_FRAME_SIDE)
        return c.path, c.video_index, w, h, 0.0

    def _outside_kept_part(self):
        return self.mode == "stabilized" and not (self.clip.trim_in <= self.position <= self._out())

    def _show_frame(self, force=False):
        src = self._frame_source()
        if src is None or not self.caps.ffmpeg:
            return
        path, index, w, h, offset = src
        t = None
        if not self.clip.is_image:
            # the stabilized preview starts at the trim start; outside the kept part show its nearest end
            t = min(max(self.position - offset, 0.0), max(0.0, self.clip.effective_duration - 0.05)) \
                if self.mode == "stabilized" else self.position
        if not force and self.shown_frame == (src, t) and self.view.paintable is None:
            return
        self.gen += 1
        gen = self.gen
        caps = self.caps
        orient = self.clip.orient
        color = None if self.mode == "stabilized" else self.clip.color  # the stabilized preview is SDR

        def fetch():
            if gen != self.gen:
                return
            try:
                data = extract_rgb(caps, path, index, t, w, h, Job(), orient=orient, color=color)
                idle(self._frame_ready, gen, src, t, w, h, data, None)
            except UserError as e:
                idle(self._frame_ready, gen, src, t, w, h, None, e)
        self.frame_worker.request(fetch)

    def _media_starting(self):
        """ play was pressed and the video is getting ready: it is in the view, waiting for its frames """
        return self.media is not None and self.pending_play is not None

    def _frame_ready(self, gen, src, t, w, h, data, err):
        # a still that was asked for before play was pressed must not take the playing video's place
        if gen != self.gen or (self.media is not None and self.media.get_playing()) or self._media_starting():
            return
        if err:
            self.view.set_message("Couldn't show this frame: {}".format(err))
            return
        self.shown_frame = (src, t)
        self.view.set_texture(rgb_texture(w, h, data))
        self.view.set_message("Outside the kept part: the stabilized preview only covers the trimmed clip"
                              if self._outside_kept_part() else "")

    def _strip_times(self, t0, t1):
        """ the filmstrip's frames over t0..t1: {key (the time in ms): time} """
        times = (t0 + (i + 0.5) * (t1 - t0) / self.STRIP_COUNT for i in range(self.STRIP_COUNT))
        return {int(round(t * 1000)): t for t in times}

    def _request_strip(self, t0=0.0, t1=None):
        """ ask for STRIP_COUNT small frames spread over t0..t1: the whole clip, or the kept part the
        timeline zooms in on when the clip is trimmed. Frames already there or on their way aren't asked
        for again; the zoomed-in frames from an earlier trim that are outside this one are let go. """
        c = self.clip
        if c.is_image or not self.caps.ffmpeg:
            return
        whole = self._strip_times(0.0, c.duration)
        zoomed = t1 is not None
        wanted = self._strip_times(t0, t1) if zoomed else whole
        if zoomed:
            for key in [k for k in c.strip if k not in whole and k not in wanted]:
                del c.strip[key]
                c.strip_requested.discard(key)
        th = 96
        tw = max(2, int(th * c.vw * float(c.vsar) / c.vh))
        caps = self.caps
        orient = c.orient
        for key, t in wanted.items():
            if key in c.strip_requested:
                continue
            c.strip_requested.add(key)

            def work(job, key=key, t=t):
                if c.removed or key not in c.strip_requested:
                    return
                try:
                    # over the whole clip, any frame near t will do (keyframes are quicker); zoomed in, the
                    # nearest keyframe may be outside the kept part, so take the frame itself
                    data = extract_rgb(caps, c.path, c.video_index, t, tw, th, job, accurate=zoomed,
                                       background=True, orient=orient, color=c.color)
                except UserError:
                    return
                if c.orient == orient:  # not turned or mirrored again meanwhile
                    idle(self._strip_ready, c, key, t, tw, th, data)
            self.app.light.submit(work, priority=1 if not zoomed else 2, name="filmstrip")

    def _request_zoomed_strip(self):
        """ when trimmed, frames for the kept part too, which the timeline spreads over its width """
        self.zoom_timer = None
        c = self.clip
        if c.trim_in > 0 or c.trim_out is not None:
            self._request_strip(c.trim_in, self._out())
        return False

    @staticmethod
    def _strip_ready(c, key, t, tw, th, data):
        if key not in c.strip_requested:  # let go while it was being made
            return
        c.strip[key] = (t, rgb_texture(tw, th, data))
        c.emit("strip")

    def _media_problem(self, text):
        self.banner.set_text(text)
        self.banner.set_visible(True)

    def _ensure_media(self):
        if self.mode == "stabilized":
            if self.clip.proxy_state != 'ready':
                return None
            path, offset = self.clip.proxy['path'], self.clip.proxy['start']
        else:
            path, offset = self.clip.path, 0.0
        if self.media is not None and self.media_path == path:
            return self.media
        self._drop_media()
        try:
            m = Gtk.MediaFile.new_for_filename(path)
        except Exception as e:
            m = None
            err = str(e)
        else:
            err = m.get_error()
            err = err.message if err else None
            if type(m).__gtype__.name == "GtkNoMediaFile":
                err = err or "GTK was built without video playback support"
        if m is None or err:
            self._media_problem("Playback isn't available ({}). You can still scrub through the clip with the "
                                "bar below.\n{}".format(err, install_hint("media")))
            return None
        m.connect("notify::timestamp", self._on_media_time)
        m.connect("notify::prepared", self._on_media_prepared)
        m.connect("notify::playing", self._on_media_playing)
        m.connect("notify::error", self._on_media_error)
        self.media, self.media_path, self.media_offset = m, path, offset
        self.update_mute()
        return m

    def update_mute(self):
        if self.media is not None:
            self.media.set_muted(self.clip.muted or self.main.mute_all)

    def _drop_media(self):
        if self.media is not None:
            self.media.pause()
            if self.view.paintable is self.media:
                self.view.set_paintable(None)
                if self.clip.thumb is not None and self.view.texture is None:
                    self.view.set_texture(self.clip.thumb)
            self.media = None
            self.media_path = None
        self.pending_play = None
        self.play_btn.set_icon_name("media-playback-start-symbolic")

    def toggle_play(self):
        if self.clip.is_image:
            return
        if self.media is not None and self.media.get_playing():
            self.media.pause()
            return
        if self._media_starting():  # pressed again before it began: don't start after all
            self.pending_play = None
            self.view.set_paintable(None)  # back to the still frame
            self._show_frame(force=True)
            return
        m = self._ensure_media()
        if m is None:
            return
        start = self.position
        if not (self.clip.trim_in <= start < self._out() - 0.05):
            start = self.clip.trim_in
        # forget any still frame still on its way: it would replace the video when it arrived
        self.gen += 1
        if self.scrub_timer:
            GLib.source_remove(self.scrub_timer)
            self.scrub_timer = None
        self.view.set_paintable(m)
        if m.is_prepared():
            m.seek(self._media_us(start))
            m.play()
        else:
            self.pending_play = start

    def _media_us(self, t):
        """ clip time -> position in the playing file, in microseconds """
        return int(max(0.0, t - self.media_offset) * 1e6)

    def _on_media_prepared(self, m, _pspec):
        if self.pending_play is not None and m.is_prepared():
            m.seek(self._media_us(self.pending_play))
            self.pending_play = None
            m.play()

    def _on_media_playing(self, m, _pspec):
        self.play_btn.set_icon_name("media-playback-pause-symbolic" if m.get_playing()
                                     else "media-playback-start-symbolic")
        if not m.get_playing():
            self.shown_frame = None

    def _on_media_time(self, m, _pspec):
        if not m.get_playing():
            return
        t = m.get_timestamp() / 1e6 + self.media_offset
        if t >= self._out():
            m.pause()
            t = self._out()
        self.position = t
        self.timeline.update(position=t)
        self._update_time()

    def _on_media_error(self, m, _pspec):
        err = m.get_error()
        if err:
            self._media_problem("Playback stopped: {}\nScrubbing with the bar below still works.".format(err.message))
            self._drop_media()
            self._show_frame(force=True)

    # ----- keys & closing

    def _scroll_side(self, side, box, ctrl, dy):
        """ a scroll over a number box: it scrolls the side bar instead, unless the box has the focus """
        focus = self.main.get_focus()
        if focus is not None and (focus is box or focus.is_ancestor(box)):
            return False
        adj = side.get_vadjustment()
        if not hasattr(ctrl, "get_unit") or ctrl.get_unit() == Gdk.ScrollUnit.WHEEL:  # (GTK 4.8 tells which)
            dy *= adj.get_page_size() ** (2 / 3)  # as far as GTK scrolls for a wheel click
        adj.set_value(min(max(adj.get_value() + dy, adj.get_lower()), adj.get_upper() - adj.get_page_size()))
        return True

    def _on_key(self, ctrl, keyval, keycode, state):
        focus = self.main.get_focus()
        if isinstance(focus, (Gtk.Text, Gtk.SpinButton, Gtk.Entry)):
            return False
        if keyval == Gdk.KEY_space:
            self.toggle_play()
        elif keyval in (Gdk.KEY_comma, Gdk.KEY_Left):
            self.step(-10 if state & Gdk.ModifierType.SHIFT_MASK else -1)
        elif keyval in (Gdk.KEY_period, Gdk.KEY_Right):
            self.step(10 if state & Gdk.ModifierType.SHIFT_MASK else 1)
        elif keyval in (Gdk.KEY_i, Gdk.KEY_I):
            self.set_trim_in()
        elif keyval in (Gdk.KEY_o, Gdk.KEY_O):
            self.set_trim_out()
        elif keyval == Gdk.KEY_Home:
            self.seek(self.clip.trim_in)
        elif keyval == Gdk.KEY_End:
            self.seek(self._out())
        else:
            return False
        return True

    def output_changed(self):
        """ the output size changed (or may have): redraw how the clip fits into it """
        self._update_fit()

    def _update_fit(self):
        ow, oh = self.main.output_size()
        self.view.output_size = (ow, oh)
        self.view.queue_draw()
        dw, dh = self.clip.display_size
        scale = min(ow / dw, oh / dh)
        sw, sh = int(dw * scale) // 2 * 2, int(dh * scale) // 2 * 2
        if ow - sw < 4 and oh - sh < 4:
            text = ""
        elif oh - sh > ow - sw:
            text = ("In the {} × {} output: shown at {} × {}, with black bars top and bottom ({} px each)."
                    .format(ow, oh, sw, sh, (oh - sh) // 2))
        else:
            text = ("In the {} × {} output: shown at {} × {}, with black bars left and right ({} px each)."
                    .format(ow, oh, sw, sh, (ow - sw) // 2))
        self.fit_label.set_text(text)
        self.fit_label.set_visible(bool(text))

    def pause(self):
        if self.media is not None:
            self.media.pause()

    def dispose(self):
        """ when another clip is shown instead: stop playback and background work for this panel """
        self.clip.edit_position = self.position
        self.frame_worker.stop()
        self.middle_worker.stop()
        self.preview_worker.stop()
        self._drop_media()
        for t in (self.scrub_timer, self.stab_timer, self.zoom_timer):
            if t:
                GLib.source_remove(t)
        if self.stab_timer:
            self._stab_settled()
        self.clip.unlisten(self._on_clip_event)


# ---------------------------------------------------------------- main window

class ClipRow(Gtk.ListBoxRow):
    def __init__(self, main, clip):
        super().__init__()
        self.main, self.clip = main, clip
        self.add_css_class("clip-row")
        box = Gtk.Box(spacing=10, margin_start=4, margin_end=4)
        handle = Gtk.Image.new_from_icon_name("list-drag-handle-symbolic")
        handle.add_css_class("drag-handle")
        handle.set_tooltip_text("Drag to reorder, or select and press Alt+↑ / Alt+↓")
        box.append(handle)

        self.thumb_stack = Gtk.Stack(width_request=112, height_request=63)
        self.thumb_stack.add_css_class("thumb")
        self.thumb_stack.set_overflow(Gtk.Overflow.HIDDEN)
        # a still icon, not a spinner: hundreds of spinning rows make GTK redraw and re-measure the whole
        # list every frame (seconds of stalls while a big selection loads)
        waiting = Gtk.Image.new_from_icon_name("image-loading-symbolic")
        waiting.set_pixel_size(24)
        waiting.set_opacity(0.5)
        self.thumb_stack.add_named(waiting, "loading")
        self.picture = Gtk.Picture(can_shrink=True)
        set_picture_fit(self.picture, cover=False)  # whole, so a crop shows as it is
        self.thumb_stack.add_named(self.picture, "thumb")
        err_icon = Gtk.Image.new_from_icon_name("dialog-warning-symbolic")
        err_icon.set_pixel_size(28)
        self.thumb_stack.add_named(err_icon, "error")
        no_thumb = Gtk.Image.new_from_icon_name("video-x-generic-symbolic")
        no_thumb.set_pixel_size(28)
        self.thumb_stack.add_named(no_thumb, "no-thumb")
        box.append(self.thumb_stack)

        texts = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=2, hexpand=True, valign=Gtk.Align.CENTER)
        self.title = label(clip.name, ellipsize=Pango.EllipsizeMode.MIDDLE)
        self.title.set_tooltip_text(clip.path)
        self.subtitle = label("Reading…", css="subtitle", ellipsize=Pango.EllipsizeMode.END, wrap=True, lines=2)
        self.badges = label("", css="badges", ellipsize=Pango.EllipsizeMode.END, visible=False)
        self.render_label = label("", css="subtitle", ellipsize=Pango.EllipsizeMode.END, visible=False)
        self.render_status = ""
        for w in (self.title, self.subtitle, self.badges, self.render_label):
            texts.append(w)
        box.append(texts)

        self.stab_spinner = Gtk.Spinner(visible=False, tooltip_text="Analyzing camera motion")
        box.append(self.stab_spinner)
        self.mute_btn = Gtk.ToggleButton(icon_name="audio-volume-high-symbolic", valign=Gtk.Align.CENTER)
        self.mute_btn.add_css_class("flat")
        self.mute_btn.connect("toggled", self._mute_toggled)
        remove = icon_button("user-trash-symbolic", "Remove from the list (Delete)", lambda: main.remove_clip(clip))
        for w in (self.mute_btn, remove):
            box.append(w)
        self.set_child(box)

        # reordering by drag and drop
        drag = Gtk.DragSource(actions=Gdk.DragAction.MOVE)
        drag.connect("prepare", self._drag_prepare)
        drag.connect("drag-begin", self._drag_begin)
        self.add_controller(drag)
        drop = Gtk.DropTarget.new(GObject.TYPE_STRING, Gdk.DragAction.MOVE | Gdk.DragAction.COPY)
        drop.connect("motion", self._drop_motion)
        drop.connect("leave", lambda *_: self._mark(None))
        drop.connect("drop", self._drop)
        self.add_controller(drop)
        fdrop = Gtk.DropTarget.new(Gdk.FileList, Gdk.DragAction.COPY)
        fdrop.connect("motion", self._drop_motion)
        fdrop.connect("leave", lambda *_: self._mark(None))
        fdrop.connect("drop", self._drop)
        self.add_controller(fdrop)
        self.drag_point = (0, 0)
        clip.listen(self._on_clip_event)
        self.refresh()

    def _drag_prepare(self, src, x, y):
        self.drag_point = (x, y)
        return Gdk.ContentProvider.new_for_value(DND_PREFIX + str(self.clip.id))

    def _drag_begin(self, src, drag):
        src.set_icon(Gtk.WidgetPaintable.new(self), int(self.drag_point[0]), int(self.drag_point[1]))

    def _drop_motion(self, target, x, y):
        self._mark("drop-above" if y < self.get_height() / 2 else "drop-below")
        return Gdk.DragAction.MOVE if target.get_formats().contain_gtype(GObject.TYPE_STRING) else Gdk.DragAction.COPY

    def _mark(self, cls):
        for c in ("drop-above", "drop-below"):
            if c == cls:
                self.add_css_class(c)
            else:
                self.remove_css_class(c)

    def _drop(self, target, value, x, y):
        self._mark(None)
        return self.main.handle_drop(value, self, y < self.get_height() / 2)

    def _mute_toggled(self, btn):
        if self.clip.muted != btn.get_active():
            self.clip.muted = btn.get_active()
            self.clip.emit("edit")

    def _on_clip_event(self, clip, what):
        if what == "edit":
            self.set_render_status("")  # an earlier "encoded" no longer applies
        self.refresh()

    def set_render_status(self, text):
        self.render_status = text
        self.render_label.set_text(text)
        self.render_label.set_visible(bool(text))

    def refresh(self):
        c = self.clip
        if c.state == 'probing':
            self.thumb_stack.set_visible_child_name("loading")
        elif c.state == 'error':
            self.thumb_stack.set_visible_child_name("error")
            self.subtitle.set_text(c.error or "Can't be used")
            self.subtitle.add_css_class("error-text")
            self.subtitle.set_tooltip_text((c.error or "") + "\nThis file will be skipped.")
        else:
            thumb = c.list_thumb or c.thumb
            if thumb is not None:
                self.picture.set_paintable(thumb)
                self.thumb_stack.set_visible_child_name("thumb")
            elif c.thumb_failed:
                self.thumb_stack.set_visible_child_name("no-thumb")
            parts = ["{}×{}".format(*c.display_size) if c.vsar != 1 else "{}×{}".format(c.vw, c.vh)]
            if c.is_image:
                parts += ["still image", "{:g} s".format(c.image_duration)]
            else:
                parts += ["{} fps".format(fps_label(c.fps)) if c.fps else "? fps", fmt_time(c.duration, False),
                          c.vcodec, "sound" if c.has_audio else "no sound"]
            self.subtitle.set_text(" · ".join(parts))
            self.subtitle.remove_css_class("error-text")
        badges = []
        if c.effective_crop:
            badges.append("cropped to {}×{}".format(c.crop[2], c.crop[3]))
        if not c.is_image and (c.trim_in > 0 or c.trim_out is not None):
            badges.append("trimmed {}–{} ({})".format(fmt_time(c.trim_in), fmt_time(c.trim_out or c.duration),
                                                      fmt_time(c.effective_duration)))
        if c.stab_on:
            state = {"analyzing": " (analyzing {}%)".format(int(c.stab_progress * 100)),
                     "error": " (analysis failed)"}.get(c.stab_state, "")
            badges.append("stabilized" + state)
        if c.muted and c.has_audio:
            badges.append("muted")
        self.badges.set_text(" · ".join(badges))
        self.badges.set_visible(bool(badges))
        self.stab_spinner.set_visible(c.stab_on and c.stab_state == 'analyzing')
        self.stab_spinner.set_spinning(c.stab_on and c.stab_state == 'analyzing')
        ok = c.state == 'ok'
        mute_all = self.main.mute_all
        self.mute_btn.set_sensitive(ok and c.has_audio and not mute_all)
        self.mute_btn.set_active(c.muted)
        self.mute_btn.set_icon_name("audio-volume-muted-symbolic" if c.muted or not c.has_audio or mute_all
                                    else "audio-volume-high-symbolic")
        self.mute_btn.set_tooltip_text("The whole output is muted" if mute_all else
                                       "No sound in this clip" if not c.has_audio else
                                       "Unmute this clip" if c.muted else "Mute this clip")


class MainWindow(Gtk.ApplicationWindow):
    def __init__(self, app):
        super().__init__(application=app, title=TITLE)
        fit_to_screen(self, 1440, 900)
        blur_on_click(self)
        self.app = app
        self.caps = app.caps
        self.clips = []
        self.rows = {}
        self.panel = None  # the ClipEditor of the selected clip
        self.thumb_timers = {}
        self.reordering = False
        self.changed_timer = None
        self.sizes_shown = None  # the sizes in the "Sizes in clips" menu, so it is rebuilt only when they change
        self.mute_all = False
        self.size_auto = self.fps_auto = self.name_auto = self.dir_auto = True
        self.out_dir = None
        self.updating = False
        self.render_job = None
        self.render_count = 0
        self.render_failed_clip = None
        self.partial_path = None
        self.result_path = None
        self.banner_keys = {}

        header = Gtk.HeaderBar()
        add = Gtk.Button(icon_name="list-add-symbolic", tooltip_text="Add clips (Ctrl+O)")
        add.connect("clicked", lambda *_: self.choose_files())
        header.pack_start(add)
        menu = Gio.Menu()
        menu.append("Split a video at its cuts…", "win.split")
        menu.append("What can this ffmpeg do?", "win.caps")
        menu.append("About", "win.about")
        mb = Gtk.MenuButton(icon_name="open-menu-symbolic", menu_model=menu, tooltip_text="Menu")
        header.pack_end(mb)
        self.preview_btn = Gtk.Button(label="Preview", tooltip_text="Make a quick low-resolution version of the "
                                      "result and play it")
        self.preview_btn.connect("clicked", lambda *_: self.start_render(preview=True))
        header.pack_end(self.preview_btn)
        self.set_titlebar(header)
        self.header_widgets = (add, mb, self.preview_btn)
        for name, cb in (("caps", self._show_caps), ("about", self._about), ("split", self.choose_split),
                         ("add-files", self.choose_files), ("add-folder", self.choose_source_folder)):
            a = Gio.SimpleAction.new(name, None)
            a.connect("activate", lambda *_a, cb=cb: cb())
            self.add_action(a)

        outer = Gtk.Box(orientation=Gtk.Orientation.VERTICAL)
        self.banner_box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL)
        outer.append(self.banner_box)

        self.listbox = Gtk.ListBox(selection_mode=Gtk.SelectionMode.SINGLE)
        self.listbox.add_css_class("boxed-list")
        self.listbox.set_margin_top(12)
        self.listbox.set_margin_start(12)
        self.listbox.set_margin_end(12)
        self.listbox.set_valign(Gtk.Align.START)
        self.listbox.connect("row-selected", self._selection_changed)
        content = Gtk.Box(orientation=Gtk.Orientation.VERTICAL)
        content.append(self.listbox)
        content.append(self._build_drop_zone())
        self.scroller = Gtk.ScrolledWindow(vexpand=True, hscrollbar_policy=Gtk.PolicyType.NEVER)
        self.scroller.set_child(content)
        drop = Gtk.DropTarget.new(GObject.TYPE_NONE, Gdk.DragAction.COPY | Gdk.DragAction.MOVE)
        drop.set_gtypes([Gdk.FileList, GObject.TYPE_STRING])
        drop.connect("drop", lambda t, v, x, y: self.handle_drop(v, None, False))
        self.scroller.add_controller(drop)
        self.scroller.set_size_request(380, -1)

        # the selected clip's crop / trim / stabilize panel
        self.panel_stack = Gtk.Stack()
        self.panel_note = label("", xalign=0.5, css="hint", wrap=True, valign=Gtk.Align.CENTER)
        self.panel_note.set_margin_start(24)
        self.panel_note.set_margin_end(24)
        self.panel_stack.add_named(self.panel_note, "note")
        self.panel_box = Gtk.Box()
        self.panel_stack.add_named(self.panel_box, "panel")
        paned = Gtk.Paned(orientation=Gtk.Orientation.HORIZONTAL, vexpand=True, position=440,
                          resize_start_child=False, shrink_start_child=False, shrink_end_child=False)
        paned.set_start_child(self.scroller)
        paned.set_end_child(self.panel_stack)
        outer.append(paned)
        self.show_panel(None)

        outer.append(Gtk.Separator())
        outer.append(self._build_settings())
        outer.append(self._build_footer())
        # while saving, the window shrinks to just a progress bar
        # not homogeneous, so the small page really makes the window small
        self.stack = Gtk.Stack(hhomogeneous=False, vhomogeneous=False)
        self.stack.add_named(outer, "full")
        self.stack.add_named(self._build_compact(), "compact")
        self.set_child(self.stack)
        self.full_size = None

        sc = Gtk.ShortcutController()
        for accel, cb in (("<Control>o", self.choose_files), ("<Control>Return", self.on_combine),
                          ("<Alt>Up", lambda: self._move_selected(-1)), ("<Alt>Down", lambda: self._move_selected(1)),
                          ("Delete", self._remove_selected)):
            sc.add_shortcut(Gtk.Shortcut.new(Gtk.ShortcutTrigger.parse_string(accel),
                                             Gtk.CallbackAction.new(lambda *a, cb=cb: (cb(), True)[1])))
        self.add_controller(sc)
        self.connect("close-request", self._on_close_request)
        self.on_clips_changed()

    # ----- layout

    def _build_drop_zone(self):
        """ always visible under the list: where files can be dropped, with a split + button """
        zone = Gtk.Box(spacing=12, margin_start=12, margin_end=12, margin_top=12, margin_bottom=12,
                       valign=Gtk.Align.START)
        zone.add_css_class("drop-zone")
        zone.append(label("Drop videos or pictures here, or click +", css="hint", hexpand=True,
                          valign=Gtk.Align.CENTER, wrap=True))
        menu = Gio.Menu()
        menu.append("Add files…", "win.add-files")
        menu.append("Add a folder…", "win.add-folder")
        if Adw is not None and hasattr(Adw, "SplitButton"):
            add = Adw.SplitButton(icon_name="list-add-symbolic", menu_model=menu, tooltip_text="Add files")
            if hasattr(add.props, "dropdown_tooltip"):  # libadwaita 1.2
                add.props.dropdown_tooltip = "More ways to add clips"
            add.connect("clicked", lambda *_: self.choose_files())
        else:
            add = Gtk.Box()
            add.add_css_class("linked")
            b = Gtk.Button(icon_name="list-add-symbolic", tooltip_text="Add files")
            b.connect("clicked", lambda *_: self.choose_files())
            add.append(b)
            add.append(Gtk.MenuButton(menu_model=menu, tooltip_text="More ways to add clips"))
        add.set_valign(Gtk.Align.CENTER)
        self.drop_add = add
        zone.append(add)
        return zone

    def _build_compact(self):
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=10, margin_top=18, margin_bottom=18,
                      margin_start=18, margin_end=18, valign=Gtk.Align.CENTER)
        self.compact_title = label(ellipsize=Pango.EllipsizeMode.MIDDLE)
        self.compact_status = label(css="hint", ellipsize=Pango.EllipsizeMode.END)
        self.compact_bar = Gtk.ProgressBar()
        cancel = Gtk.Button(label="Cancel", halign=Gtk.Align.END)
        cancel.connect("clicked", lambda *_: self.render_job and self.render_job.cancel())
        for w in (self.compact_title, self.compact_bar, self.compact_status, cancel):
            box.append(w)
        return box

    def _set_compact(self, on, name=""):
        if on == (self.stack.get_visible_child_name() == "compact"):
            return
        if on:
            self.full_size = self.get_default_size()
            self.was_maximized = self.is_maximized()
            if self.was_maximized:
                self.unmaximize()
            if self.panel is not None:
                self.panel.pause()
            self.compact_title.set_markup("<b>{}</b>".format(GLib.markup_escape_text("Saving " + name)))
            self.compact_status.set_text("Starting…")
            self.compact_bar.set_fraction(0)
            self.stack.set_visible_child_name("compact")
            self.set_default_size(440, 1)  # as small as the progress view allows
        else:
            self.stack.set_visible_child_name("full")
            if self.full_size:
                self.set_default_size(*self.full_size)
                # and again once GTK has settled, or a quick shrink-and-grow can leave it small
                GLib.idle_add(lambda size=self.full_size: (self.set_default_size(*size), False)[1])
            if getattr(self, "was_maximized", False):
                self.maximize()
            self.set_title(TITLE)
        for w in self.header_widgets:
            w.set_visible(not on)

    def _build_settings(self):
        g = Gtk.Grid(column_spacing=8, row_spacing=8, margin_top=10, margin_bottom=6, margin_start=12, margin_end=12)
        g.attach(label("Save as"), 0, 0, 1, 1)
        self.name_entry = Gtk.Entry(hexpand=True, placeholder_text="combined.mkv")
        self.name_entry.connect("changed", lambda *_: self._user_edit("name"))
        self.dir_btn = folder_button(self.choose_folder)
        where = Gtk.Box(hexpand=True, css_classes=["linked"])
        where.append(self.dir_btn)
        where.append(self.name_entry)
        g.attach(where, 1, 0, 6, 1)

        g.attach(label("Size"), 0, 1, 1, 1)
        size = Gtk.Box(spacing=4)
        self.w_spin = spin(16, 16384, 2, cb=lambda: self._size_edit("w"), width=6)
        self.h_spin = spin(16, 16384, 2, cb=lambda: self._size_edit("h"), width=6)
        size.append(self.w_spin)
        size.append(label("×"))
        size.append(self.h_spin)
        self.aspect = 16 / 9  # width / height kept while the lock is on
        self.lock_check = Gtk.CheckButton(label="Lock aspect ratio", margin_start=4)
        self.lock_check.connect("toggled", lambda *_: self._remember_aspect())
        size.append(self.lock_check)
        self.sizes_btn = Gtk.MenuButton(label="Sizes in clips", tooltip_text="Use the size of one of the clips")
        self.sizes_pop = Gtk.Popover()
        self.sizes_btn.set_popover(self.sizes_pop)
        size.append(self.sizes_btn)
        self.auto_btn = icon_button("view-refresh-symbolic", "Back to the automatic size and frame rate",
                                    self._auto_settings)
        size.append(self.auto_btn)
        g.attach(size, 1, 1, 3, 1)

        g.attach(label("Frame rate", xalign=1.0), 4, 1, 1, 1)
        self.fps_entry = Gtk.Entry(width_chars=7, tooltip_text="Frames per second, e.g. 30, 29.97 or 30000/1001")
        self.fps_entry.connect("changed", lambda *_: self._user_edit("fps"))
        g.attach(self.fps_entry, 5, 1, 1, 1)

        g.attach(label("Quality"), 0, 2, 1, 1)
        self.crf_spin = spin(0, 51, 1, value=20, width=4)
        self.crf_spin.set_tooltip_text("x264 CRF: lower is better quality and bigger files (18–23 is typical)")
        q = Gtk.Box(spacing=6)
        q.append(self.crf_spin)
        q.append(label("lower = better, bigger", css="hint"))
        g.attach(q, 1, 2, 2, 1)
        g.attach(label("Mute output", xalign=1.0), 4, 2, 1, 1)
        self.mute_switch = Gtk.Switch(halign=Gtk.Align.START, valign=Gtk.Align.CENTER,
                                      tooltip_text="Make a video with no sound track")
        self.mute_switch.connect("notify::active", lambda *_: self._mute_all_changed())
        g.attach(self.mute_switch, 5, 2, 1, 1)

        # only shown when there are HDR clips
        self.hdr_label = label("HDR")
        g.attach(self.hdr_label, 0, 3, 1, 1)
        self.hdr_box = Gtk.Box(spacing=6)
        self.hdr_switch = Gtk.Switch(active=True, valign=Gtk.Align.CENTER,
                                     tooltip_text="On: when every clip is HDR of the same kind, the video is "
                                     "saved as HDR (10-bit). Otherwise HDR clips are converted to SDR, so "
                                     "all clips match.\nOff: always convert HDR to SDR.\n"
                                     "The preview and the pictures in this window are always SDR.")
        self.hdr_switch.connect("notify::active", lambda *_: self._update_hdr_note())
        self.hdr_box.append(self.hdr_switch)
        self.hdr_box.append(label("Keep HDR when all clips are HDR"))
        self.hdr_note = label("", css="hint", hexpand=True, ellipsize=Pango.EllipsizeMode.END)
        self.hdr_box.append(self.hdr_note)
        g.attach(self.hdr_box, 1, 3, 6, 1)
        self.hdr_label.set_visible(False)
        self.hdr_box.set_visible(False)
        return g

    def _hdr_plan(self, ext=None):
        """ hdr_plan for the clips as they are now and the chosen file type """
        if ext is None:
            ext = os.path.splitext(self.name_entry.get_text().strip())[1].lower() or ".mkv"
        colors = [c.color for c in self.clips if c.state == 'ok']
        return hdr_plan(self.caps, colors, self.hdr_switch.get_active(), ext)

    def _update_hdr_note(self):
        any_hdr = any(c.hdr for c in self.clips if c.state == 'ok')
        self.hdr_label.set_visible(any_hdr)
        self.hdr_box.set_visible(any_hdr)
        if any_hdr:
            note = self._hdr_plan()[1] if self.caps.checked else ""
            self.hdr_note.set_text(note)
            self.hdr_note.set_tooltip_text(note)

    def _build_footer(self):
        box = Gtk.Box(spacing=8, margin_top=6, margin_bottom=12, margin_start=12, margin_end=12)
        self.status = label("", hexpand=True, ellipsize=Pango.EllipsizeMode.END)
        box.append(self.status)
        self.progress = Gtk.ProgressBar(visible=False, valign=Gtk.Align.CENTER, width_request=200)
        box.append(self.progress)
        self.folder_btn = Gtk.Button(label="Show in folder", visible=False)
        self.folder_btn.connect("clicked", lambda *_: show_in_folder(self.result_path, self))
        self.play_btn = Gtk.Button(label="Play", visible=False)
        self.play_btn.connect("clicked", lambda *_: launch_uri(Gio.File.new_for_path(self.result_path).get_uri(), self))
        self.cancel_btn = Gtk.Button(label="Cancel", visible=False)
        self.cancel_btn.connect("clicked", lambda *_: self.render_job and self.render_job.cancel())
        self.combine_btn = Gtk.Button(label="Combine", css_classes=["suggested-action"])
        self.combine_btn.connect("clicked", lambda *_: self.on_combine())
        for w in (self.folder_btn, self.play_btn, self.cancel_btn, self.combine_btn):
            box.append(w)
        return box

    # ----- banners

    def add_banner(self, kind, text, details=None, key=None):
        if key and key in self.banner_keys:
            return
        row = Gtk.Box(spacing=8)
        row.add_css_class("vc-banner")
        row.add_css_class(kind)
        icon = Gtk.Image.new_from_icon_name("dialog-error-symbolic" if kind == "error" else "dialog-warning-symbolic"
                                            if kind == "warning" else "dialog-information-symbolic")
        row.append(icon)
        row.append(label(text, wrap=True, hexpand=True, selectable=True))
        if details:
            b = Gtk.Button(label="Details", valign=Gtk.Align.CENTER)
            b.connect("clicked", lambda *_: message_dialog(self, "Details", text, details, kind=kind))
            row.append(b)
        close = icon_button("window-close-symbolic", "Dismiss")
        close.connect("clicked", lambda *_: (self.banner_box.remove(row), self.banner_keys.pop(key, None)))
        row.append(close)
        self.banner_box.append(row)
        if key:
            self.banner_keys[key] = row

    def caps_ready(self):
        for kind, text, details in self.caps.problems:
            self.add_banner(kind, text, details, key=text)
        if self.panel is not None:
            self.show_panel(self.panel.clip)  # it was built before knowing what ffmpeg can do
        self.on_clips_changed()

    # ----- clips

    ROW_BATCH = 25

    def add_paths(self, paths, index=None):
        """ add clips at index (the end by default). Hundreds of them are added a batch at a time, after the
        window has been drawn, so it shows at once and stays responsive. """
        paths = list(paths)
        index = len(self.clips) if index is None else index
        index = self._add_rows(paths[:self.ROW_BATCH], index)
        rest = paths[self.ROW_BATCH:]
        if not rest:
            return

        def more():
            nonlocal index, rest
            index = self._add_rows(rest[:self.ROW_BATCH], min(index, len(self.clips)))
            rest = rest[self.ROW_BATCH:]
            return bool(rest)
        GLib.idle_add(more, priority=GLib.PRIORITY_DEFAULT_IDLE)  # after redraws, which come first

    def _add_rows(self, paths, index):
        for p in paths:
            c = Clip(p)
            self.clips.insert(index, c)
            row = ClipRow(self, c)
            self.rows[c.id] = row
            self.listbox.insert(row, index)
            if self.listbox.get_selected_row() is None:
                self.listbox.select_row(row)
            index += 1
            c.listen(self._on_clip_event)
            self.app.light.submit(lambda job, c=c: self._probe(job, c), priority=0 if index < 8 else 1, name="probe")
        self.on_clips_changed()
        return index

    def _probe(self, job, c):
        if c.removed:
            return
        try:
            info, err = probe_file(self.caps, c.path, job), None
        except UserError as e:
            info, err = None, e
        idle(self._probe_done, c, info, err)

    def _probe_done(self, c, info, err):
        if c.removed:
            return
        if err:
            c.state, c.error = 'error', str(err)
            log("can't use", c.path, "|", err, err.details or "")
        else:
            c.apply_probe(info)
            self.app.light.submit(lambda job: self._thumbnail(job, c), priority=2, name="thumbnail")
        c.emit("probe")

    @staticmethod
    def _thumb_time(c):
        """ a frame a little way into the kept part of the clip """
        return None if c.is_image else c.trim_in + min(c.effective_duration * 0.1, 5.0)

    def _thumbnail(self, job, c):
        if c.removed or not self.caps.ffmpeg:
            return
        th = 126
        tw = max(2, min(400, int(th * c.vw * float(c.vsar) / c.vh)))
        orient = c.orient
        try:
            data = extract_rgb(self.caps, c.path, c.video_index, self._thumb_time(c), tw, th, job,
                               accurate=False, background=True, orient=orient, color=c.color)
        except UserError as e:
            log("no thumbnail for", c.path, "|", e)
            idle(self._thumb_failed, c)
            return
        idle(self._thumb_done, c, tw, th, data, orient)

    def _list_thumb_wanted(self, c):
        """ (crop, time) the list thumbnail should show, or None when the plain thumbnail will do """
        t = self._thumb_time(c)
        if c.effective_crop is None and (t is None or abs(t - min(c.duration * 0.1, 5.0)) < 0.01):
            return None
        return (c.effective_crop, t, c.orient)

    def _refresh_list_thumb(self, c):
        """ after an edit: remake the list thumbnail if the crop or trim changed (once the edits settle) """
        want = self._list_thumb_wanted(c)
        if want == c.list_thumb_for:
            return
        if want is None:
            c.list_thumb = c.list_thumb_for = None
            c.emit("thumb")
            return
        timer = self.thumb_timers.pop(c.id, None)
        if timer:
            GLib.source_remove(timer)

        def make():
            self.thumb_timers.pop(c.id, None)
            if c.removed or self._list_thumb_wanted(c) != want:
                return False
            crop, t, orient = want
            w, h = (crop[2], crop[3]) if crop else (c.vw, c.vh)
            th = 126
            tw = max(2, min(400, int(th * w * float(c.vsar) / h)))

            def work(job):
                try:
                    data = extract_rgb(self.caps, c.path, c.video_index, t, tw, th, job, accurate=False,
                                       background=True, crop=crop, orient=orient, color=c.color)
                except UserError as e:
                    log("no thumbnail for", c.path, "|", e)
                    return
                idle(done, data)

            def done(data):
                if self._list_thumb_wanted(c) == want:  # still what the clip looks like
                    c.list_thumb, c.list_thumb_for = rgb_texture(tw, th, data), want
                    c.emit("thumb")
            self.app.light.submit(work, priority=1, name="list thumbnail")
            return False
        self.thumb_timers[c.id] = GLib.timeout_add(400, make)

    @staticmethod
    def _thumb_failed(c):
        c.thumb_failed = True
        c.emit("thumb")

    @staticmethod
    def _thumb_done(c, tw, th, data, orient=(0, False)):
        if c.orient != orient:
            return  # turned or mirrored again meanwhile; a newer one is on its way
        c.thumb, c.thumb_orient = rgb_texture(tw, th, data), orient
        c.emit("thumb")

    def _on_clip_event(self, clip, what):
        if what == "probe" and self._selected_clip() is clip:
            self.show_panel(clip)  # it was showing "Reading…"
        if what == "edit":
            if clip.thumb_orient != clip.orient and clip.state == 'ok':
                self.app.light.submit(lambda job: self._thumbnail(job, clip), priority=1, name="thumbnail")
            self._refresh_list_thumb(clip)
        if what in ("probe", "edit", "stab"):
            self._clips_changed_soon()

    def _clips_changed_soon(self):
        """ on_clips_changed once for a burst of events (hundreds of probes finishing, a crop being dragged):
        it looks at every clip, so calling it for each event would be quadratic """
        if self.changed_timer is None:
            self.changed_timer = GLib.timeout_add(120, self._clips_changed_now)

    def _clips_changed_now(self):
        self.changed_timer = None
        self.on_clips_changed()
        return False

    def remove_clip(self, c):
        if self.render_job:
            return
        c.removed = True
        self.app.cancel_stab(c)
        self.app.drop_proxy(c)
        if self.panel is not None and self.panel.clip is c:
            self.show_panel(None)
        idx = self.clips.index(c)
        self.clips.remove(c)
        row = self.rows.pop(c.id)
        c.unlisten(row._on_clip_event)
        self.listbox.remove(row)
        if self.clips:
            self.listbox.select_row(self.rows[self.clips[min(idx, len(self.clips) - 1)].id])
        self.on_clips_changed()

    def move_clip(self, c, delta, to=None):
        if self.render_job:
            return
        idx = self.clips.index(c)
        new = to if to is not None else min(max(idx + delta, 0), len(self.clips) - 1)
        if new == idx:
            return
        self.clips.pop(idx)
        self.clips.insert(new, c)
        row = self.rows[c.id]
        self.reordering = True
        try:
            self.listbox.remove(row)
            self.listbox.insert(row, new)
            self.listbox.select_row(row)
        finally:
            self.reordering = False
        if self.panel is None or self.panel.clip is not c:
            self.show_panel(c)
        self.on_clips_changed()

    def _selected_clip(self):
        row = self.listbox.get_selected_row()
        return row.clip if row is not None else None

    def _move_selected(self, delta):
        c = self._selected_clip()
        if c:
            self.move_clip(c, delta)

    def _remove_selected(self):
        # only when the list has the keyboard focus, so Delete in the editor panel can't remove a clip
        focus = self.get_focus()
        if focus is None or not (focus is self.listbox or focus.is_ancestor(self.listbox)):
            return
        c = self._selected_clip()
        if c:
            self.remove_clip(c)

    def handle_drop(self, value, row, before):
        """ a drop of a clip row (reorder) or of files (add) onto a row or the list """
        if self.render_job:
            return False
        index = len(self.clips)
        if row is not None:
            index = self.clips.index(row.clip) + (0 if before else 1)
        if isinstance(value, str) and value.startswith(DND_PREFIX):
            try:
                cid = int(value[len(DND_PREFIX):])
            except ValueError:
                return False
            c = next((c for c in self.clips if c.id == cid), None)
            if c is None:
                return False
            old = self.clips.index(c)
            self.move_clip(c, 0, to=index - 1 if old < index else index)
            return True
        if isinstance(value, str):
            # only URIs and absolute paths: any other dropped text is not a file
            lines = [u.strip() for u in value.splitlines()]
            paths = [uri_to_path(u) for u in lines if re.match(r"[a-z][a-z0-9+.-]*://", u) or u.startswith("/")]
        else:
            paths = [f.get_path() for f in value.get_files()]
        paths = [p for p in paths if p]
        if not paths:
            return False
        self.add_paths(expand_paths(paths), index)
        return True

    def choose_files(self):
        if self.render_job:
            return
        start = os.path.dirname(self.clips[0].path) if self.clips else os.path.expanduser("~")
        if hasattr(Gtk, "FileDialog"):
            dlg = Gtk.FileDialog(title="Add clips", modal=True)
            filters = Gio.ListStore.new(Gtk.FileFilter)
            for name, mimes in (("Videos and pictures", ("video/*", "image/*")), ("All files", ())):
                f = Gtk.FileFilter()
                f.set_name(name)
                for m in mimes:
                    f.add_mime_type(m)
                if not mimes:
                    f.add_pattern("*")
                filters.append(f)
            dlg.set_filters(filters)
            dlg.set_initial_folder(Gio.File.new_for_path(start))

            def done(d, res):
                try:
                    files = d.open_multiple_finish(res)
                except GLib.Error:
                    return  # cancelled
                paths = [files.get_item(i).get_path() for i in range(files.get_n_items())]
                self.add_paths(sorted((p for p in paths if p), key=natural_key))
            dlg.open_multiple(self, None, done)
        else:
            dlg = Gtk.FileChooserNative.new("Add clips", self, Gtk.FileChooserAction.OPEN, "Add", "Cancel")
            dlg.set_select_multiple(True)

            def response(d, r):
                if r == Gtk.ResponseType.ACCEPT:
                    files = d.get_files()
                    paths = [files.get_item(i).get_path() for i in range(files.get_n_items())]
                    self.add_paths(sorted((p for p in paths if p), key=natural_key))
                self._native = None
            dlg.connect("response", response)
            self._native = dlg
            dlg.show()

    def choose_split(self, path=None):
        """ open the split window for a video (asking which, unless given) """
        if path:
            self.app.open_split(path, self)
            return
        clip = self._selected_clip()
        start = os.path.dirname(clip.path) if clip else None
        pick_video(self, "Split which video?", lambda p: p and self.app.open_split(p, self), start)

    def choose_source_folder(self):
        """ add every video and picture in a folder """
        if self.render_job:
            return

        def add(path):
            found = expand_paths([path])
            if found:
                self.add_paths(found)
            else:
                message_dialog(self, "Nothing to add", "There are no videos or pictures in {}.".format(path),
                               kind="info")
        start = os.path.dirname(self.clips[-1].path) if self.clips else os.path.expanduser("~")
        if hasattr(Gtk, "FileDialog"):
            dlg = Gtk.FileDialog(title="Add a folder", modal=True)
            dlg.set_initial_folder(Gio.File.new_for_path(start))

            def done(d, res):
                try:
                    f = d.select_folder_finish(res)
                except GLib.Error:
                    return
                if f and f.get_path():
                    add(f.get_path())
            dlg.select_folder(self, None, done)
        else:
            dlg = Gtk.FileChooserNative.new("Add a folder", self, Gtk.FileChooserAction.SELECT_FOLDER, "Add", "Cancel")

            def response(d, r):
                if r == Gtk.ResponseType.ACCEPT and d.get_file() and d.get_file().get_path():
                    add(d.get_file().get_path())
                self._native = None
            dlg.connect("response", response)
            self._native = dlg
            dlg.show()

    def choose_folder(self):
        if hasattr(Gtk, "FileDialog"):
            dlg = Gtk.FileDialog(title="Save in", modal=True)
            if self.out_dir:
                dlg.set_initial_folder(Gio.File.new_for_path(self.out_dir))

            def done(d, res):
                try:
                    f = d.select_folder_finish(res)
                except GLib.Error:
                    return
                if f and f.get_path():
                    self.out_dir = f.get_path()
                    self.dir_auto = False
                    self.on_clips_changed()
            dlg.select_folder(self, None, done)
        else:
            dlg = Gtk.FileChooserNative.new("Save in", self, Gtk.FileChooserAction.SELECT_FOLDER, "Select", "Cancel")

            def response(d, r):
                if r == Gtk.ResponseType.ACCEPT and d.get_file() and d.get_file().get_path():
                    self.out_dir = d.get_file().get_path()
                    self.dir_auto = False
                    self.on_clips_changed()
                self._native = None
            dlg.connect("response", response)
            self._native = dlg
            dlg.show()

    # ----- editors

    def _selection_changed(self, listbox, row):
        if self.reordering:
            return  # moving a row unselects and reselects it; keep its panel
        clip = row.clip if row is not None else None
        if self.panel is None or self.panel.clip is not clip:
            self.show_panel(clip)

    def show_panel(self, clip):
        """ show the clip's crop / trim / stabilize panel (or a note when there's nothing to edit) """
        if self.panel is not None:
            self.panel.dispose()
            self.panel_box.remove(self.panel)
            self.panel = None
        if clip is not None and clip.state == 'ok':
            self.panel = ClipEditor(self, clip)
            self.panel_box.append(self.panel)
            self.panel_stack.set_visible_child_name("panel")
            return
        if clip is None:
            note = ("Add some videos or pictures." if not self.clips else
                    "Select a clip on the left to crop, trim, stabilize or mute it.")
        elif clip.state == 'probing':
            note = "Reading {}…".format(clip.name)
        else:
            note = "{} can't be used: {}".format(clip.name, clip.error)
        self.panel_note.set_text(note)
        self.panel_stack.set_visible_child_name("note")

    # ----- settings

    def _user_edit(self, what):
        if self.updating:
            return
        setattr(self, what + "_auto", False)
        self.on_clips_changed()  # (which also redraws the panel's output frame)

    def _size_edit(self, which):
        """ the width or height was changed by hand: with the lock on, change the other one to match """
        if self.updating:
            return
        if self.lock_check.get_active() and self.aspect > 0:
            w, h = self.output_size()
            self.updating = True
            if which == "w":
                self.h_spin.set_value(round_up_even(int(round(w / self.aspect))))
            else:
                self.w_spin.set_value(round_up_even(int(round(h * self.aspect))))
            self.updating = False
        self._user_edit("size")

    def _remember_aspect(self):
        """ the ratio to keep: the size when the lock was turned on, or when a new size was picked """
        w, h = self.output_size()
        if h > 0:
            self.aspect = w / h
        ratio = aspect_text(w, h)
        self.lock_check.set_label("Lock aspect ratio ({})".format(ratio) if self.lock_check.get_active()
                                  else "Lock aspect ratio")
        self.lock_check.set_tooltip_text("Changing the width changes the height to keep {}, and the other way "
                                         "round".format(ratio))

    def _auto_settings(self):
        self.size_auto = self.fps_auto = True
        self.on_clips_changed()

    def _mute_all_changed(self):
        self.mute_all = self.mute_switch.get_active()
        for row in self.rows.values():
            row.refresh()
        if self.panel is not None:
            self.panel.update_mute()
        self.on_clips_changed()

    def output_size(self):
        return int(self.w_spin.get_value()), int(self.h_spin.get_value())

    def on_clips_changed(self):
        ok = [c for c in self.clips if c.state == 'ok']
        self.updating = True
        try:
            w, h, fps = default_settings(self.clips)
            # not while a crop is being dragged: the frame shows how it fits the output as it was, and the
            # size catches up when it is let go
            view = getattr(self.panel, "view", None)
            if self.size_auto and not (view is not None and view.drag is not None):
                self.w_spin.set_value(w)
                self.h_spin.set_value(h)
                self._remember_aspect()
            if self.fps_auto:
                self.fps_entry.set_text(fps_label(fps))
            if self.name_auto:
                first = safe_stem(os.path.splitext(self.clips[0].name)[0], "video") if self.clips else None
                self.name_entry.set_text(first + "-combined.mkv" if first else "combined.mkv")
            if self.dir_auto:
                d = os.path.dirname(os.path.abspath(self.clips[0].path)) if self.clips else os.path.expanduser("~")
                if not os.access(d, os.W_OK):
                    d = os.path.expanduser("~/Videos") if os.path.isdir(os.path.expanduser("~/Videos")) \
                        else os.path.expanduser("~")
                self.out_dir = d
        finally:
            self.updating = False
        dirs = {os.path.dirname(os.path.abspath(c.path)) for c in self.clips}
        show_folder(self.dir_btn, self.out_dir, dirs.pop() if len(dirs) == 1 else None)
        self._fill_sizes(ok)
        self._update_hdr_note()
        self.listbox.set_visible(bool(self.clips))
        if self.panel is not None:
            self.panel.output_changed()
        if self.panel is None and self._selected_clip() is None:
            self.show_panel(None)  # keep the note right ("Add some…" / "Select a clip…")

        waiting = sum(1 for c in self.clips if c.state == 'probing')
        bad = sum(1 for c in self.clips if c.state == 'error')
        total = sum(c.effective_duration for c in ok)
        if self.render_job is None:
            parts = []
            if ok:
                parts.append("{} clip{} · {}".format(len(ok), "" if len(ok) == 1 else "s", fmt_time(total, False)))
            if waiting:
                parts.append("reading {} more…".format(waiting))
            if bad:
                parts.append("{} can't be used".format(bad))
            if not self.caps.checked:
                parts.append("checking ffmpeg…")
            self.status.set_text(" · ".join(parts) or "No clips yet")
        can = bool(ok) and not waiting and self.caps.checked and self.caps.ok and self.render_job is None
        self.combine_btn.set_sensitive(can)
        self.preview_btn.set_sensitive(can)

    def _fill_sizes(self, ok):
        counts = {}
        for c in ok:
            size = c.display_size
            counts[size] = counts.get(size, 0) + 1
        if counts == self.sizes_shown:
            return
        self.sizes_shown = counts
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=2)
        for (w, h), n in sorted(counts.items(), key=lambda kv: -kv[1]):
            b = Gtk.Button(label="{} × {}   ({} clip{})".format(w, h, n, "" if n == 1 else "s"))
            b.add_css_class("flat")
            b.connect("clicked", lambda _b, w=w, h=h: self._pick_size(w, h))
            box.append(b)
        if not counts:
            box.append(label("No clips yet"))
        self.sizes_pop.set_child(box)

    def _pick_size(self, w, h):
        self.sizes_pop.popdown()
        self.size_auto = False
        self.updating = True
        self.w_spin.set_value(round_up_even(w))
        self.h_spin.set_value(round_up_even(h))
        self.updating = False
        self._remember_aspect()
        if self.panel is not None:
            self.panel.output_changed()

    def collect_settings(self, preview=False):
        """ (settings, output path), or None after telling the user what's wrong.
        A preview is saved in the cache, so it skips the output name and folder checks. """
        fps = parse_fps(self.fps_entry.get_text())
        if fps is None:
            message_dialog(self, "Invalid frame rate", "“{}” isn't a frame rate. Use a number like 30, 29.97 "
                           "or 30000/1001.".format(self.fps_entry.get_text()))
            return None
        w, h = self.output_size()
        if preview:
            return RenderSettings(round_up_even(w), round_up_even(h), fps, self.mute_all, ext=".mp4"), None
        name = self.name_entry.get_text().strip() or "combined.mkv"
        if "/" in name:
            message_dialog(self, "Invalid file name", "The file name can't contain “/”. Choose the folder with "
                           "the button next to it.")
            return None
        ext = os.path.splitext(name)[1].lower()
        if not ext:
            name, ext = name + ".mkv", ".mkv"
        if ext not in OUTPUT_EXTS:
            message_dialog(self, "Unsupported file type", "Can't make “{}” files. Use one of: {}."
                           .format(ext, ", ".join(OUTPUT_EXTS)))
            return None
        if not self.out_dir or not os.path.isdir(self.out_dir) or not os.access(self.out_dir, os.W_OK):
            message_dialog(self, "Can't save there", "The folder {} doesn't exist or isn't writable. "
                           "Choose another folder.".format(self.out_dir))
            return None
        s = RenderSettings(round_up_even(w), round_up_even(h), fps, self.mute_all, int(self.crf_spin.get_value()),
                           ext=ext)
        return s, os.path.join(self.out_dir, name)

    # ----- rendering

    def on_combine(self):
        if not self.combine_btn.get_sensitive():
            return
        got = self.collect_settings()
        if not got:
            return
        s, out = got
        if os.path.exists(out):
            message_dialog(self, "Replace {}?".format(os.path.basename(out)),
                           "A file with this name already exists in {}.".format(os.path.dirname(out)),
                           kind="question",
                           buttons=[("Cancel", None, None), ("Replace", "replace", "destructive")],
                           on_response=lambda r: r == "replace" and self.start_render(False, got))
            return
        self.start_render(False, got)

    def start_render(self, preview, got=None, ram_ok=False):
        if self.render_job is not None or not self.combine_btn.get_sensitive():
            return
        got = got or self.collect_settings(preview)
        if not got:
            return
        s, out = got
        clips = [c for c in self.clips if c.state == 'ok']
        if not preview:
            s.hdr, note = self._hdr_plan(s.ext)
            if note:
                log(note)
        try:
            parts_dir = session_dir("parts")
            parts = [part_spec(self.caps, c, s, parts_dir, preview) for c in clips]
        except (UserError, OSError) as e:
            message_dialog(self, "Can't start", str(e), getattr(e, "details", None))
            return
        warning = None if ram_ok else self._ram_warning(clips, parts, s, preview, parts_dir)
        if warning:
            message_dialog(self, "This may not fit in RAM", warning, kind="warning",
                           buttons=[("Cancel", None, None), ("Start anyway", "go", "suggested")],
                           on_response=lambda r: r == "go" and self.start_render(preview, got, ram_ok=True))
            return
        try:
            self.render_count += 1
            list_file = os.path.join(session_dir(), "join-{}.txt".format(self.render_count))
            if preview:
                for old in os.listdir(session_dir("preview")):  # only the newest preview is kept
                    os.remove(os.path.join(session_dir("preview"), old))
                target = partial = os.path.join(session_dir("preview"), "preview-{}.mp4".format(self.render_count))
        except (UserError, OSError) as e:
            message_dialog(self, "Can't start", str(e), getattr(e, "details", None))
            return
        if not preview:
            # the output itself is the only thing written to disk
            target = out
            remove_stale_partials(os.path.dirname(out))
            stem, ext = os.path.splitext(os.path.basename(out))
            # unique per run, so two windows saving under the same name can't collide
            partial = os.path.join(os.path.dirname(out), ".{}.partial-{}{}".format(stem, os.getpid(), ext))
        join_cmd = join_command(self.caps, s, list_file, partial, preview)
        keep, keep_dirs = self._ram_keep(parts)
        for c in self.clips:
            self.rows[c.id].set_render_status("waiting…" if c.state == 'ok' else "")
        self.partial_path = partial
        self.render_job = Job(name="render")
        self.render_failed_clip = None
        self._set_busy(True, "Making a preview…" if preview else "Starting…")
        if not preview:
            self._set_compact(True, os.path.basename(target))
        threading.Thread(target=self._render_thread, daemon=True, name="render",
                         args=(self.render_job, parts, list_file, join_cmd, partial, target, preview, keep,
                               keep_dirs)).start()

    def _ram_keep(self, parts):
        """ the temporary files still needed: this run's parts and motion data, and each clip's
        current motion data and stabilized preview (which the editor may be using) """
        keep = {p['out'] for p in parts} | {p['analysis']['trf'] for p in parts if p['analysis']}
        for c in self.clips:
            if c.proxy:
                keep.add(c.proxy['path'])
            if c.state == 'ok' and c.stab_on and self.caps.stab_method == "vidstab":
                try:
                    keep.add(stab_analysis_spec(c)['trf'])
                except (UserError, Cancelled):
                    pass
        return keep, [session_dir(d) for d in ("parts", "stab", "proxy")]

    def _ram_warning(self, clips, parts, s, preview, parts_dir):
        """ estimate the RAM the temporary files need; a warning text if it may not fit """
        need = sum(estimate_part_bytes(self.caps, c, s, preview)
                   for c, p in zip(clips, parts) if not os.path.exists(p['out']))
        # vid.stab's motion data: about 2-3 KB per frame
        need += sum(3000 * float(c.fps or 30) * c.effective_duration
                    for c, p in zip(clips, parts) if p['analysis'] and not os.path.exists(p['analysis']['trf']))
        if preview:  # the joined preview is kept in RAM as well
            need += sum(estimate_part_bytes(self.caps, c, s, True) for c in clips)
        keep, keep_dirs = self._ram_keep(parts)
        freed = 0
        for d in keep_dirs + ([session_dir("preview")] if preview else []):
            for name in os.listdir(d):
                path = os.path.join(d, name)
                if path not in keep:
                    try:
                        freed += os.path.getsize(path)
                    except OSError:
                        pass
        return ram_warning(need, freed, os.path.dirname(session_dir()))

    def _render_thread(self, job, parts, list_file, join_cmd, partial, target, preview, keep, keep_dirs):
        """ encode each clip that changed into its part, then join the parts """
        ok = False
        total = sum(p['duration'] for p in parts) or 1.0
        done = 0.0     # seconds of output finished, reused parts included
        encoded = 0.0  # seconds actually encoded in this run, for the time estimate
        start = time.monotonic()

        def progress(cid, f, p_done, label):
            idle(self._row_status, cid, "{} {}%".format(label, int(f * 100)))
            left = None
            work = encoded + f * p_done
            if work > 0.5:
                left = (time.monotonic() - start) * (total - done - f * p_done) / work
            idle(self._render_progress, (done + f * p_done) / total, left)

        try:
            # RAM is precious: drop temporary files that neither this run nor any clip needs any more
            parts_dir = os.path.dirname(parts[0]['out']) if parts else None
            for d in keep_dirs:
                for name in os.listdir(d):
                    path = os.path.join(d, name)
                    if path not in keep and ".tmp" not in name:  # .tmp: still being written
                        try:
                            os.remove(path)
                        except OSError:
                            pass
            for i, p in enumerate(parts):
                cid = p['clip_id']
                which = "{} ({}/{})".format(p['name'], i + 1, len(parts))
                if os.path.exists(p['out']):
                    done += p['duration']
                    idle(self._row_status, cid, "✓ unchanged since the last run")
                    continue
                self.render_failed_clip = cid
                spec = p['analysis']
                if spec and not os.path.exists(spec['trf']):
                    idle(self._render_status, "Analyzing camera motion in {}…".format(which))
                    run_stab_analysis(self.caps, spec, job,
                                      lambda f, cid=cid: idle(self._row_status, cid,
                                                              "analyzing camera motion {}%".format(int(f * 100))))
                idle(self._render_status, ("Previewing " if preview else "Encoding ") + which + "…")
                tmp = "{}.tmp-{}.mkv".format(p['out'][:-4], os.getpid())
                if shutil.disk_usage(parts_dir).free < 32 * 2**20:
                    raise UserError(ram_full_message())
                try:
                    job.run_progress(p['cmd'][:-1] + [tmp], p['duration'],
                                     lambda f, cid=cid, d=p['duration']: progress(cid, f, d, "encoding"),
                                     background=True)
                    os.replace(tmp, p['out'])
                finally:
                    if os.path.exists(tmp):
                        os.remove(tmp)
                done += p['duration']
                encoded += p['duration']
                idle(self._row_status, cid, "✓ encoded")
            self.render_failed_clip = None
            idle(self._render_status, "Joining the clips…")
            idle(self._render_progress, 1.0, None)
            write_concat_list(list_file, [p['out'] for p in parts])
            job.run_progress(join_cmd, total, lambda f: None, background=True)
            if not preview:
                os.replace(partial, target)
            ok = True
            idle(self._render_done, target, preview, None)
        except Cancelled:
            idle(self._render_done, target, preview, "cancelled")
        except UserError as e:
            if "No space left on device" in (e.details or "") and self.render_failed_clip is not None:
                e = UserError(ram_full_message(), e.details)  # the RAM folder filled up, not the disk
            idle(self._render_done, target, preview, e)
        except Exception as e:
            report_exception(*sys.exc_info(), context="render")
            idle(self._render_done, target, preview, UserError(str(e)))
        finally:
            for f in ([] if ok else [partial]) + [list_file]:
                try:
                    os.remove(f)
                except OSError:
                    pass

    def _row_status(self, cid, text):
        row = self.rows.get(cid)
        if row is not None:
            row.set_render_status(text)

    def _set_busy(self, busy, text=""):
        for w in (self.listbox, self.drop_add, self.name_entry, self.dir_btn, self.w_spin, self.h_spin,
                  self.lock_check, self.sizes_btn, self.auto_btn, self.fps_entry, self.crf_spin, self.mute_switch):
            w.set_sensitive(not busy)
        self.progress.set_visible(busy)
        self.progress.set_fraction(0)
        self.cancel_btn.set_visible(busy)
        self.combine_btn.set_visible(not busy)
        self.folder_btn.set_visible(False)
        self.play_btn.set_visible(False)
        self.preview_btn.set_sensitive(not busy)
        if text:
            self.status.set_text(text)

    def _render_status(self, text):
        self.status.set_text(text)
        self.compact_status.set_text(text)
        self.status_base = text

    def _render_progress(self, f, left):
        """ overall progress; left is the estimated seconds remaining, or None """
        self.progress.set_fraction(f)
        text = "{} {}%".format(getattr(self, "status_base", ""), int(f * 100))
        if left is not None:
            text += " · about {} left".format(fmt_time(left, False))
        self.status.set_text(text)
        self.compact_status.set_text(text)
        self.compact_bar.set_fraction(f)
        if self.stack.get_visible_child_name() == "compact":
            self.set_title("{}% · Saving".format(int(f * 100)))

    def _render_done(self, target, preview, err):
        self.render_job = None
        self.partial_path = None
        if err is None and not preview and self.app.from_nautilus:
            # started from Files: the job is done, so is the app
            self.app.notify("Video saved", os.path.basename(target))
            self.close()
            return
        self._set_compact(False)
        self._set_busy(False)
        self.on_clips_changed()
        # keep the "✓" notes; mark the clip that failed; clear "waiting…" and half-done ones
        for cid, row in self.rows.items():
            if row.render_status.startswith("✓"):
                continue
            failed = cid == self.render_failed_clip and err not in (None, "cancelled")
            row.set_render_status("✗ this clip failed (see the message)" if failed else "")
        if err == "cancelled":
            self.status.set_text("Cancelled.")
        elif err is not None:
            self.status.set_text("Failed: {}".format(str(err).splitlines()[0] if str(err) else "error"))
            message_dialog(self, "The video couldn't be made", str(err), err.details)
        elif preview:
            self.status.set_text("Preview ready.")
            PreviewWindow(self, target).present()
        else:
            self.result_path = target
            self.status.set_text("Saved {}".format(os.path.basename(target)))
            self.folder_btn.set_visible(True)
            self.play_btn.set_visible(True)
            if not self.is_active():
                self.app.notify("Video saved", os.path.basename(target))

    def _on_close_request(self, *_):
        if self.render_job is None:
            self.show_panel(None)  # stops its playback and background work
            if self.changed_timer:
                GLib.source_remove(self.changed_timer)
                self.changed_timer = None
            return False
        message_dialog(self, "Stop making the video?", "The video isn't finished. Closing now throws away "
                       "what has been done so far.", kind="question",
                       buttons=[("Keep going", None, None), ("Stop and close", "stop", "destructive")],
                       on_response=self._really_close)
        return True

    def _really_close(self, r):
        if r == "stop" and self.render_job:
            self.render_job.cancel()
            self.render_job = None
            self.close()

    # ----- menu

    def _show_caps(self):
        problems = "\n".join("{}: {}".format(k, t) for k, t, _ in self.caps.problems)
        media = "unknown"
        try:
            m = Gtk.MediaFile.new()
            media = "not available" if type(m).__gtype__.name == "GtkNoMediaFile" else "available"
        except Exception as e:
            media = "not available ({})".format(e)
        message_dialog(self, "ffmpeg capabilities", self.caps.describe() + "\nvideo playback in GTK: " + media
                       + ("\n\n" + problems if problems else ""), kind="info")

    def _about(self):
        message_dialog(self, "{} {}".format(APP_NAME, VERSION),
                       "Join video clips and pictures into one video with ffmpeg.\n\n" + os.path.realpath(__file__),
                       kind="info")


class PreviewWindow(Gtk.Window):
    def __init__(self, main, path):
        super().__init__(title="Preview — " + APP_NAME, default_width=800, default_height=520)
        self.set_transient_for(main)
        blur_on_click(self)
        self.path = path
        video = Gtk.Video.new_for_filename(path)
        video.set_autoplay(True)
        self.set_child(video)
        stream = video.get_media_stream()
        if stream is None or type(stream).__gtype__.name == "GtkNoMediaFile" or stream.get_error():
            # no playback in GTK: hand it to the default player instead
            GLib.idle_add(lambda: (self.close(), launch_uri(Gio.File.new_for_path(path).get_uri(), main), False)[2])
        self.connect("close-request", self._closed)
        keys = Gtk.EventControllerKey()
        keys.connect("key-pressed", lambda c, kv, kc, st: (self.close(), True)[1] if kv == Gdk.KEY_Escape else False)
        self.add_controller(keys)
        self.video = video

    def _closed(self, *_):
        stream = self.video.get_media_stream()
        if stream is not None:
            stream.pause()
        return False


# ---------------------------------------------------------------- splitting a video at its cuts

SPLIT_THUMB_SCORE = 0.08  # frames changing at least this much come with a thumbnail from the analysis
SPLIT_THUMB_MAX = 1500    # thumbnails kept from the analysis (about 60 KB each); the weakest are dropped


def split_thumb_size(src):
    """ the analysis pictures: 192 px on the long side """
    w, h = src['width'] * float(src['sar']), src['height']
    if w >= h:
        return 192, max(2, round_up_even(192 * h / w))
    return max(2, round_up_even(192 * w / h)), 192


def scene_scores(caps, src, job, on_batch, fps_mode=True):
    """ one pass through the video, decoding every frame once (and never seeking, so even a huge file is
    just read from start to end). Passed on in batches while ffmpeg works:
    on_batch(scores, pictures, keyframes): [(time, score)] with the scene-change score of every frame
    (0 = same picture, 1 = all new), [(time, rgb bytes)] with a small picture of each frame scoring at
    least SPLIT_THUMB_SCORE, and [time] of the keyframes (where a cut without re-encoding can be) """
    tw, th = split_thumb_size(src)
    # HDR pictures are made SDR (at their small size, so it costs little)
    sdr = sdr_filter(src['color'], rgb=True) + "," if needs_sdr(caps, src.get('color'), None) else ""
    graph = ("[0:{}]scale={}:{}:flags=fast_bilinear,{}split=2[a][b];"
             "[a]select='gte(scene\\,0)',metadata@scores=mode=print:key=lavfi.scene_score,"
             "metadata=mode=select:key=lavfi.scene_score:value={}:function=greater,"
             "metadata@pictures=mode=print:key=lavfi.scene_score,format=rgb24[t];"
             "[b]select='eq(key\\,1)',metadata=mode=add:key=vc.key:value=1,"
             "metadata@keys=mode=print:key=vc.key[k]").format(src['video_index'], tw, th, sdr, SPLIT_THUMB_SCORE)
    cmd = [caps.ffmpeg, "-nostdin", "-hide_banner", "-nostats", "-loglevel", "info", "-i", src['path'],
           "-filter_complex", graph, "-map", "[t]"]
    # without this, raw output is padded with copies to a constant frame rate
    cmd += ["-fps_mode", "passthrough"] if fps_mode else ["-vsync", "0"]
    cmd += ["-f", "rawvideo", "pipe:1", "-map", "[k]", "-f", "null", "-"]
    p = job.popen(cmd, background=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0)
    size = tw * th * 3
    lock = threading.Lock()
    pics, pic_times = deque(), deque()

    def read_pictures():
        buf = b""
        while True:
            chunk = p.stdout.read(size - len(buf))
            if not chunk:
                return
            buf += chunk
            if len(buf) == size:
                with lock:
                    pics.append(buf)
                buf = b""
    reader = threading.Thread(target=read_pictures, daemon=True, name="split-pictures")
    reader.start()
    tail = deque(maxlen=60)
    scores, thumbs, keys, sent = [], [], [], time.monotonic()
    printed = {}  # the time each printing filter (scores, pictures, keys) just printed
    try:
        for raw in p.stderr:
            line = raw.decode("utf-8", "replace")
            m = re.search(r"\[metadata@(scores|pictures|keys) @", line)
            if m is None:
                tail.append(line.rstrip())
                continue
            who = m.group(1)
            if "pts_time:" in line:
                t = re.search(r"pts_time:\s*(-?[0-9.]+(?:e[-+]?\d+)?)", line)
                printed[who] = float(t.group(1)) if t else None
            elif "=" in line and printed.get(who) is not None:
                t, printed[who] = printed[who], None
                if who == "scores":
                    try:
                        scores.append((t, float(line.rsplit("=", 1)[1])))
                    except ValueError:
                        pass
                elif who == "pictures":
                    pic_times.append(t)
                else:
                    keys.append(t)
            now = time.monotonic()
            if scores and now - sent > 0.25:
                with lock:
                    while pics and pic_times:
                        thumbs.append((pic_times.popleft(), pics.popleft()))
                on_batch(scores, thumbs, keys)
                scores, thumbs, keys, sent = [], [], [], now
        p.wait()
        reader.join(10)
    finally:
        job._release(p)
    with lock:
        while pics and pic_times:
            thumbs.append((pic_times.popleft(), pics.popleft()))
    if scores or thumbs or keys:
        on_batch(scores, thumbs, keys)
    job.check()
    if p.returncode != 0:
        err = "\n".join(tail)
        if fps_mode and "fps_mode" in err:  # an ffmpeg older than 5.1
            return scene_scores(caps, src, job, on_batch, fps_mode=False)
        raise UserError(ffmpeg_summary(err) or "ffmpeg couldn't read the whole video.",
                        err + "\n\n$ " + shlex.join(cmd))


def propose_cuts(times, scores, threshold, min_len, duration, fixed=()):
    """ where to cut: frames whose scene score reaches the threshold, the strongest first, skipping any
    closer than min_len to a cut already chosen (or to the start or end). [(time, score)] """
    chosen = sorted(fixed)
    found = []
    for i in sorted((i for i, s in enumerate(scores) if s >= threshold), key=lambda i: -scores[i]):
        t = times[i]
        if t < min_len or duration - t < min_len:
            continue
        k = bisect.bisect_left(chosen, t)
        if (k > 0 and t - chosen[k - 1] < min_len) or (k < len(chosen) and chosen[k] - t < min_len):
            continue
        chosen.insert(k, t)
        found.append((t, scores[i]))
    return sorted(found)


def split_command(caps, src, run, at_end, cuts, s, pattern, eps):
    """ one ffmpeg run that re-encodes a stretch run = (start, end) of the source and cuts it into pieces
    at `cuts`, each piece starting on its exact frame. The source is read straight through: one seek to
    the start of the stretch (with the file's index, so it is quick even in a huge file) and no seeking
    per piece. A keyframe is forced on each cut frame and the segment muxer starts a new file there.
    eps (a quarter frame) keeps the frame at `start` and drops the one at `end`. HDR is kept as s.hdr
    says, or made SDR. """
    start, end = run
    v_args, a_args = codec_args(caps, s)
    if not s.hdr:
        v_args = v_args + ["-pix_fmt", "yuv420p"]
        if needs_sdr(caps, src.get('color'), None):
            v_args += ["-vf", sdr_filter(src['color'])]
    cmd = [caps.ffmpeg, "-nostdin", "-y", "-hide_banner", "-loglevel", "error", "-progress", "pipe:1"]
    offset = 0.0
    if start > 0:
        offset = max(0.0, start - eps)
        cmd += ["-ss", secs(offset)]
    cmd += ["-i", src['path']]
    if not at_end:
        cmd += ["-t", secs(end - start)]
    cmd += ["-map", "0:{}".format(src['video_index'])]
    if src['audio_index'] is not None:
        cmd += ["-map", "0:{}".format(src['audio_index'])]
    cmd += ["-map_metadata", "0", "-map_chapters", "-1"] + v_args
    if src['audio_index'] is not None:
        cmd += a_args
    # in the output, frame t of the source is at t - offset; split just before each cut frame
    inner = [secs(max(0.0, c - offset - eps)) for c in cuts]
    if inner:
        cmd += ["-force_key_frames", ",".join(inner)]
    cmd += ["-f", "segment", "-reset_timestamps", "1", "-segment_start_number", "1"]
    if inner:
        cmd += ["-segment_times", ",".join(inner)]
    if s.ext in (".mp4", ".m4v", ".mov"):
        cmd += ["-segment_format_options", "movflags=+faststart"]
    return cmd + [pattern]


def copy_split_command(caps, src, piece, last, partial, eps, frames=None):
    """ ffmpeg command copying one piece without re-encoding. The piece starts on a keyframe; the seek
    there uses the file's index, so it is quick even in a huge file, and nothing is decoded. `frames`
    (the piece's frame count) stops the video exactly: -t alone lets a few frames of the next piece in. """
    start, end = piece
    cmd = [caps.ffmpeg, "-nostdin", "-y", "-hide_banner", "-loglevel", "error", "-progress", "pipe:1"]
    if start > 0:
        cmd += ["-ss", secs(start + eps)]  # lands on the keyframe at `start`, the last one before this
    cmd += ["-i", src['path']]
    if not last:
        cmd += ["-t", secs(end - start)]
        if frames:
            cmd += ["-frames:v", str(frames)]
    cmd += ["-map", "0:{}".format(src['video_index'])]
    if src['audio_index'] is not None:
        cmd += ["-map", "0:{}".format(src['audio_index'])]
    cmd += ["-c", "copy", "-map_metadata", "0", "-map_chapters", "-1", "-avoid_negative_ts", "make_zero"]
    if partial.endswith((".mp4", ".m4v", ".mov")):
        cmd += ["-movflags", "+faststart"]
    return cmd + [partial]


def gop_check(caps, src, keys, job, eps, packets=24):
    """ for keyframe times `keys` (ffmpeg's times, as the analysis gives them): does a piece copied from
    there play cleanly? Not when the keyframe opens an "open GOP": frames shown just before it are
    stored just after it and depend on the frames before, so the previous piece loses its last frames
    and this one starts with broken ones. ffprobe reads a few packets after each keyframe (an indexed
    seek, nothing decoded); one that is shown earlier than the keyframe means an open GOP.
    {time: True (clean) or False}. A keyframe it can't find counts as clean. """
    start = src.get('start') or 0.0
    found = {}
    for i in range(0, len(keys), 100):
        chunk = keys[i:i + 100]
        job.check()
        # just past each keyframe, so the seek lands on it rather than on the one before
        intervals = ",".join("{}%+#{}".format(secs(k + start + eps), packets) for k in chunk)
        cmd = [caps.ffprobe, "-v", "error", "-select_streams", str(src['video_index']), "-read_intervals",
               intervals, "-show_entries", "packet=pts_time,flags", "-of", "csv=p=0", src['path']]
        out, _ = job.run(cmd, timeout=300, background=True)
        packets_read = []
        for line in out.decode("utf-8", "replace").splitlines():
            parts = line.strip().split(",")
            try:
                packets_read.append((float(parts[0]), "K" in parts[1]))
            except (ValueError, IndexError):
                continue  # "N/A"
        for k in chunk:
            kt = k + start
            found[k] = True
            for j, (pt, key) in enumerate(packets_read):
                if key and abs(pt - kt) < 0.002:
                    for pt2, key2 in packets_read[j + 1:j + packets]:
                        if key2:
                            break
                        if pt2 < kt - 0.0005:
                            found[k] = False
                            break
                    break
    return found


class SplitData:
    """ what the analysis has found. Its thread adds to it; the window and the cut-finding worker read
    copies. One lock, held only briefly, so the window never waits on the analysis. """

    def __init__(self, bins):
        self.lock = threading.Lock()
        self.times, self.scores, self.keyframes = [], [], []
        self.pics = {}       # time (to the ms) -> rgb bytes of the analysis picture
        self.pic_heap = []   # (score, time to the ms): the weakest picture is dropped first
        self.bins = [0.0] * bins  # the highest score in each slice of the video, for the graph
        self.duration = 0.0  # the graph's time scale
        self.reached = 0.0
        self.gop = {}        # keyframe time (to the ms) -> a piece copied from there plays cleanly

    def set_duration(self, duration):
        with self.lock:
            self.duration = duration
            self._rebin()

    def add(self, scores, pics, keys):
        """ from the analysis thread; returns the times (to the ms) of the new pictures """
        new = []
        with self.lock:
            for t, s in scores:
                self.times.append(t)
                self.scores.append(s)
            self.keyframes.extend(keys)
            for t, data in pics:
                k = round(t, 3)
                i = bisect.bisect_left(self.times, t - 1e-6)
                self.pics[k] = data
                heapq.heappush(self.pic_heap, (self.scores[i] if i < len(self.scores) else 0.0, k))
                new.append(k)
            while len(self.pics) > SPLIT_THUMB_MAX:
                self.pics.pop(heapq.heappop(self.pic_heap)[1], None)
            if scores:
                self.reached = max(self.reached, scores[-1][0])
                if self.reached > self.duration:  # longer than the file said: rescale the graph
                    self.duration = self.reached * 1.1 + 1
                    self._rebin()
                else:
                    self._bin(scores)
        return new

    def _bin(self, scores):
        n, d, bins = len(self.bins), self.duration, self.bins
        if d <= 0:
            return
        for t, s in scores:
            i = min(n - 1, max(0, int(t / d * n)))
            if s > bins[i]:
                bins[i] = s

    def _rebin(self):
        self.bins = [0.0] * len(self.bins)
        self._bin(zip(self.times, self.scores))

    def graph_state(self):
        with self.lock:
            return list(self.bins), self.duration, self.reached

    def snapshot(self):
        with self.lock:
            return list(self.times), list(self.scores), list(self.keyframes), dict(self.gop)

    def pic(self, k):
        with self.lock:
            return self.pics.get(k)


class CutGraph(Gtk.Widget):
    """ how much the picture changes at each moment of the video, with the threshold line and the cuts.
    Clicking a found cut turns it off or on again; clicking elsewhere adds a cut there (and clicking
    one you added removes it). It only draws: the numbers are worked out elsewhere. """

    def __init__(self, on_hover, on_click):
        super().__init__()
        self.set_hexpand(True)
        self.set_size_request(300, 120)
        self.on_hover, self.on_click = on_hover, on_click
        self.duration = 0.0
        self.bins = []
        self.reached = 0.0  # analysed up to here
        self.threshold = 0.3
        self.cuts = []      # (time, kind): "auto", "off" (turned off), "manual", "lost" (no clean keyframe)
        self.selected = None  # (start, end) of the piece picked in the list
        self.hover_x = None
        click = Gtk.GestureClick()
        click.connect("released", lambda g, n, x, y: self._clicked(x))
        self.add_controller(click)
        motion = Gtk.EventControllerMotion()
        motion.connect("motion", self._motion)
        motion.connect("leave", self._leave)
        self.add_controller(motion)
        self.set_cursor_from_name("pointer")

    def _x(self, t):
        return t / self.duration * self.get_width() if self.duration > 0 else 0

    def _t(self, x):
        return min(max(x / max(1, self.get_width()), 0), 1) * self.duration

    def set_state(self, bins, duration, reached):
        self.bins, self.duration, self.reached = bins, duration, reached
        self.queue_draw()

    def cut_near(self, x, tol=6):
        best = None
        for i, (t, kind) in enumerate(self.cuts):
            d = abs(self._x(t) - x)
            if d <= tol and (best is None or d < best[0]):
                best = (d, i)
        return None if best is None else best[1]

    def _clicked(self, x):
        if self.duration > 0:
            self.on_click(self._t(x), self.cut_near(x))

    def _motion(self, ctrl, x, y):
        self.hover_x = x
        self.on_hover(self._t(x), self.cut_near(x))
        self.queue_draw()

    def _leave(self, ctrl):
        self.hover_x = None
        self.on_hover(None, None)
        self.queue_draw()

    def do_snapshot(self, snap):
        W, H = self.get_width(), self.get_height()
        snap.append_color(C("#1b1b1b"), R(0, 0, W, H))
        if self.duration <= 0:
            return
        top = 14  # room for the cut markers' heads
        gh = H - top
        snap.append_color(C("#262626"), R(0, 0, self._x(self.reached), H))
        # the pieces, in alternating shades, and the one picked in the list
        bounds = [0.0] + sorted(t for t, k in self.cuts if k in ("auto", "manual")) + [self.duration]
        for i in range(1, len(bounds) - 1, 2):
            x0, x1 = self._x(bounds[i]), self._x(bounds[i + 1])
            snap.append_color(C("rgba(255,255,255,0.05)"), R(x0, top, x1 - x0, gh))
        if self.selected:
            a, b = self.selected
            snap.append_color(C("rgba(53,132,228,0.35)"), R(self._x(a), top, self._x(b) - self._x(a), gh))
        n = len(self.bins)
        bw = W / max(1, n)
        low, high = C("#5d87b8"), C("#f5a623")
        # on a square-root scale, so the small changes (camera moving) show as well as the cuts
        for i, s in enumerate(self.bins):
            if s > 0.0005:
                h = max(1.0, math.sqrt(min(1.0, s)) * gh)
                snap.append_color(high if s >= self.threshold else low, R(i * bw, H - h, max(1.0, bw), h))
        y = H - math.sqrt(self.threshold) * gh
        snap.append_color(C("rgba(255,255,255,0.6)"), R(0, y, W, 1))
        for t, kind in self.cuts:
            x = round(self._x(t))
            if kind in ("off", "lost"):
                dash = C("rgba(200,200,200,0.55)") if kind == "off" else C("rgba(255,90,90,0.8)")
                for yy in range(top, H, 6):
                    snap.append_color(dash, R(x, yy, 1, 3))
                snap.append_color(C("#8a8a8a") if kind == "off" else C("#ff5a5a"), R(x - 4, 0, 9, 9))
                snap.append_color(C("#1b1b1b"), R(x - 3, 1, 7, 7))
            else:
                color = C("#4fd1ff") if kind == "manual" else C("#ffd400")
                snap.append_color(C("black"), R(x - 2, 0, 4, H))
                snap.append_color(color, R(x - 1, 0, 2, H))
                snap.append_color(color, R(x - 4, 0, 9, 9))
        if self.hover_x is not None:
            snap.append_color(C("rgba(255,255,255,0.8)"), R(self.hover_x - 0.5, 0, 1, H))


class PieceItem(GObject.Object):
    """ one piece in the split window's list (the list only makes rows for the pieces on screen) """
    def __init__(self, piece):
        super().__init__()
        self.piece = piece
        self.number = 0
        self.status = ""


class SplitWindow(Gtk.ApplicationWindow):
    """ finds the cuts in a video (where the picture suddenly changes) and saves the pieces between the
    chosen cuts as separate videos: the opposite of combining.

    The GUI thread only ever does small things. The analysis thread keeps the scores, keyframes and
    pictures (SplitData) and works out the graph; a worker turns them into cuts and pieces; another
    checks keyframes for fast mode; the list only makes rows for the pieces on screen. """
    BINS = 1200
    SMALL_KEEP = 400  # list thumbnails kept as textures

    def __init__(self, app, path, parent=None):
        super().__init__(application=app, title="Split Video")
        blur_on_click(self)
        self.app, self.caps, self.path = app, app.caps, path
        self.src = None        # the probe facts, with 'path'
        self.data = SplitData(self.BINS)
        self.duration = 0.0
        self.fps = 30.0
        self.analysed = False
        self.analysis_job = None
        self.split_job = None
        self.gop_job = Job(name="keyframes")
        self.gop_lock = threading.Lock()
        self.gop_queue = []     # keyframes waiting to be checked
        self.gop_asked = set()  # keyframes queued or being checked
        self.gop_pending = []   # keyframes the current pieces need checked before a fast split
        self.partials = set()   # unfinished output files, removed if the split stops
        self.off = set()        # found cuts turned off by hand (times rounded to the ms)
        self.manual = []        # cuts added by hand
        self.cuts = []          # [(time, kind)] as found; the graph shows them moved to keyframes in fast mode
        self.lost = 0           # cuts that can't be made without re-encoding
        self.pieces = []        # [(start, end)]
        self.items = {}         # piece -> PieceItem
        self.bound = {}         # piece -> the row showing it
        self.names = {}         # piece -> file name
        self.skipped = set()    # pieces not to save, as (start, end) to the ms
        self.small = collections.OrderedDict()  # time (to the ms) -> list thumbnail texture
        self.big = collections.OrderedDict()    # time (to the ms) -> large preview texture
        self.thumb_jobs = {}
        self.recompute_timer = None
        self.compute_gen = 0
        self.splicing = False
        self.preview_worker = LatestOnly("split-preview")
        self.cut_worker = LatestOnly("split-cuts")
        self.gop_worker = LatestOnly("split-keyframes")
        self.out_dir = os.path.dirname(os.path.abspath(path))
        self.selected = None
        self.result_paths = []
        self.closing = False
        fit_to_screen(self, 1150, 860, parent)
        if parent is not None:
            self.set_transient_for(parent)

        header = Gtk.HeaderBar()
        title = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, valign=Gtk.Align.CENTER)
        title.append(label("Split Video", css="title", xalign=0.5))
        name = label(os.path.basename(path), css="subtitle", xalign=0.5, ellipsize=Pango.EllipsizeMode.MIDDLE,
                     max_width_chars=60)
        name.set_tooltip_text(path)
        title.append(name)
        header.set_title_widget(title)
        self.set_titlebar(header)

        page = Gtk.Box(orientation=Gtk.Orientation.VERTICAL)
        self.banner = label("", css="vc-banner warning", wrap=True, visible=False)
        page.append(self.banner)
        # the pictures above, everything else below; the divider between them can be dragged
        paned = Gtk.Paned(orientation=Gtk.Orientation.VERTICAL, vexpand=True, wide_handle=True)
        page.append(paned)
        outer = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=8, margin_top=8, margin_bottom=12,
                        margin_start=12, margin_end=12)

        # the frames either side of the cut (or the one under the pointer)
        pv = Gtk.Box(spacing=10, homogeneous=True, margin_top=10, margin_start=12, margin_end=12,
                     height_request=120)
        self.pv_pics, self.pv_caps = [], []
        for i in range(2):
            col = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=4)
            pic = Gtk.Picture(can_shrink=True, vexpand=True)
            set_picture_fit(pic, cover=False)
            pic.add_css_class("thumb")
            cap = label("", xalign=0.5, css="hint")
            col.append(pic)
            col.append(cap)
            pv.append(col)
            self.pv_pics.append(pic)
            self.pv_caps.append(cap)
        paned.set_start_child(pv)
        paned.set_resize_start_child(True)
        paned.set_shrink_start_child(False)
        paned.set_end_child(outer)
        paned.set_shrink_end_child(False)
        GLib.idle_add(lambda: (paned.set_position(int(self.get_height() * 0.36)) if self.get_height() > 0 else
                               paned.set_position(280), False)[1])

        self.graph = CutGraph(self._on_hover, self._on_graph_click)
        outer.append(self.graph)
        outer.append(label("Yellow: a cut found in the video (click it to leave it out). Blue: a cut you added "
                           "(click anywhere to add one, click it again to remove it).", css="hint", wrap=True))

        ctl = Gtk.Box(spacing=8)
        ctl.append(label("Change needed for a cut"))
        self.threshold_scale = Gtk.Scale.new_with_range(Gtk.Orientation.HORIZONTAL, 5, 90, 1)
        self.threshold_scale.set_value(30)
        self.threshold_scale.set_hexpand(True)
        self.threshold_scale.set_draw_value(True)
        if hasattr(self.threshold_scale, "set_format_value_func"):  # GTK 4.10
            self.threshold_scale.set_format_value_func(lambda s, v: "{:.0f} %".format(v))
        self.threshold_scale.set_tooltip_text("Lower finds more cuts (also camera pans and flashes); "
                                              "higher finds only clear changes of scene")
        self.threshold_scale.connect("value-changed", lambda *_: self._schedule_recompute(60))
        ctl.append(self.threshold_scale)
        ctl.append(label("Shortest piece (s)"))
        self.min_spin = spin(0.1, 600, 0.5, digits=1, value=1.0, cb=lambda: self._schedule_recompute(60), width=5)
        self.min_spin.set_tooltip_text("Cuts closer together than this are skipped (the clearer one is kept)")
        ctl.append(self.min_spin)
        outer.append(ctl)

        # the pieces: a list view, which only makes rows for the pieces on screen (there can be thousands)
        self.store = Gio.ListStore.new(PieceItem)
        self.selection = Gtk.SingleSelection(model=self.store, autoselect=False, can_unselect=True)
        self.selection.connect("notify::selected-item", lambda *_: self._piece_selected())
        factory = Gtk.SignalListItemFactory()
        factory.connect("setup", self._row_setup)
        factory.connect("bind", self._row_bind)
        factory.connect("unbind", self._row_unbind)
        self.piece_view = Gtk.ListView(model=self.selection, factory=factory)
        sw = Gtk.ScrolledWindow(hscrollbar_policy=Gtk.PolicyType.NEVER, vexpand=True, height_request=130)
        sw.set_child(self.piece_view)
        frame = Gtk.Frame()
        frame.set_child(sw)
        outer.append(frame)

        # where and how to save
        g = Gtk.Grid(column_spacing=8, row_spacing=8)
        g.attach(label("Names"), 0, 0, 1, 1)
        self.name_entry = Gtk.Entry(hexpand=True, text=safe_stem(os.path.splitext(os.path.basename(path))[0],
                                                                    "video") + "-part")
        self.name_entry.set_tooltip_text("Each piece is saved as this name followed by its number")
        self.name_entry.connect("changed", lambda *_: self._update_names())
        self.dir_btn = folder_button(self._choose_folder)
        where = Gtk.Box(hexpand=True, css_classes=["linked"])
        where.append(self.dir_btn)
        where.append(self.name_entry)
        g.attach(where, 1, 0, 1, 1)
        ext = os.path.splitext(path)[1].lower()
        self.exts = list(OUTPUT_EXTS)
        self.ext_drop = dropdown(self.exts, self.exts.index(ext) if ext in self.exts else 0, self._update_names)
        g.attach(self.ext_drop, 2, 0, 1, 1)
        g.attach(label("Cutting"), 0, 1, 1, 1)
        mode = Gtk.Box(spacing=8)
        self.mode_drop = dropdown(["Exact: at the cut frame (re-encodes)",
                                   "Fast: no re-encoding (each cut moves to the next clean keyframe)"], 0,
                                  self._mode_changed)
        mode.append(self.mode_drop)
        self.quality_label = label("Quality")
        mode.append(self.quality_label)
        self.crf_spin = spin(0, 51, 1, value=18, width=4)
        self.crf_spin.set_tooltip_text("x264 CRF: lower is better quality and bigger files")
        mode.append(self.crf_spin)
        g.attach(mode, 1, 1, 4, 1)
        outer.append(g)

        foot = Gtk.Box(spacing=8)
        self.status = label("Reading the video…", hexpand=True, ellipsize=Pango.EllipsizeMode.END)
        foot.append(self.status)
        self.progress = Gtk.ProgressBar(valign=Gtk.Align.CENTER, width_request=200)
        foot.append(self.progress)
        self.folder_btn = Gtk.Button(label="Show in folder", visible=False)
        self.folder_btn.connect("clicked", lambda *_: show_in_folder(self.result_paths[0], self))
        self.cancel_btn = Gtk.Button(label="Cancel", visible=False)
        self.cancel_btn.connect("clicked", lambda *_: self.split_job and self.split_job.cancel())
        self.split_btn = Gtk.Button(label="Split", css_classes=["suggested-action"], sensitive=False)
        self.split_btn.connect("clicked", lambda *_: self.start_split())
        for w in (self.folder_btn, self.cancel_btn, self.split_btn):
            foot.append(w)
        outer.append(foot)
        self.set_child(page)

        keys = Gtk.EventControllerKey()
        keys.connect("key-pressed", lambda c, kv, kc, st: (self.close(), True)[1] if kv == Gdk.KEY_Escape else False)
        self.add_controller(keys)
        self.connect("close-request", self._on_close_request)
        self._update_dir()
        self._mode_changed()
        app.split_windows.add(self)
        self.analysis_job = Job(name="scene analysis")
        threading.Thread(target=self._analyse, args=(self.analysis_job,), daemon=True, name="split-analysis").start()

    # ----- finding the cuts (in the analysis thread, then the cut worker)

    def _analyse(self, job):
        try:
            if not self.app.caps_known.wait(120) or not self.caps.ok:
                raise UserError("ffmpeg isn't working, so the video can't be split.")
            src = probe_file(self.caps, self.path, job)
            if src['is_image']:
                raise UserError("This is a picture, not a video, so there is nothing to split.")
            src['path'] = self.path
            self.data.set_duration(src['duration'] or 0.0)
            idle(self._probed, src)

            def batch(scores, pics, keys):  # in this thread: the window only gets the small results
                new = self.data.add(scores, pics, keys)
                idle(self._analysis_progress, self.data.graph_state(), new)
            err = None
            try:
                scene_scores(self.caps, src, job, batch)
            except UserError as e:
                err = e
            times = self.data.times
            fps = float(src['fps'] or 30)
            if times:  # the real length, and the graph scaled to it
                self.data.set_duration(max(src['duration'] or 0.0, times[-1] + 1 / fps))
            idle(self._analysed, err, self.data.graph_state())
        except Cancelled:
            pass
        except UserError as e:
            idle(self._analysed, e, None)
        except Exception as e:
            report_exception(*sys.exc_info(), context="scene analysis")
            idle(self._analysed, e, None)

    def _probed(self, src):
        self.src = src
        self.duration = src['duration'] or 0.0
        self.fps = float(src['fps'] or 30)
        self.status.set_text("Looking for cuts…")
        self._show_frames([(0.0, "Start")])

    def _analysis_progress(self, state, new_pics):
        if self.closing:
            return
        self.graph.set_state(*state)
        self.duration = max(self.duration, state[2])
        if state[1] > 0:
            self.progress.set_fraction(min(1.0, state[2] / max(state[1], self.duration or state[1])))
        # rows on screen whose picture just came
        for piece, box in list(self.bound.items()):
            if round(piece[0], 3) in new_pics:
                box.pic.set_paintable(self._small_texture(piece[0]))
        self._schedule_recompute(300)

    def _analysed(self, err, state):
        self.analysed = True
        self.progress.set_visible(False)
        if state is not None:
            self.graph.set_state(*state)
            self.duration = state[1] if self.data.times else self.duration
        if err is not None:
            self.banner.set_text(str(err) if not self.data.times else
                                 "Only part of the video could be read ({}), so cuts after {} aren't known."
                                 .format(err, fmt_time(self.graph.reached)))
            self.banner.set_visible(True)
            if not self.data.times:
                self.status.set_text("Can't split this video.")
                return
        self._schedule_recompute(0)
        for piece, box in list(self.bound.items()):  # pictures the analysis didn't bring
            box.pic.set_paintable(self._small_texture(piece[0]))

    def _schedule_recompute(self, delay):
        if self.recompute_timer:
            GLib.source_remove(self.recompute_timer)
        self.recompute_timer = GLib.timeout_add(delay, self._recompute)

    def _recompute(self):
        """ ask the worker for the cuts and pieces with the current settings """
        self.recompute_timer = None
        if self.src is None or self.closing:
            return False
        self.compute_gen += 1
        params = dict(gen=self.compute_gen, threshold=self.threshold_scale.get_value() / 100,
                      min_len=self.min_spin.get_value(), manual=tuple(self.manual), off=frozenset(self.off),
                      fast=self._fast(), analysed=self.analysed, duration=self.duration)
        self.cut_worker.request(lambda: self._compute(**params))
        return False

    def _compute(self, gen, threshold, min_len, manual, off, fast, analysed, duration):
        """ in the cut worker: cuts, where they really fall (keyframes in fast mode), and the pieces """
        times, scores, keyframes, gop = self.data.snapshot()
        # until the analysis is done, the video's end isn't a limit yet
        found = propose_cuts(times, scores, threshold, min_len, duration if analysed else float("inf"), manual)
        cuts = sorted([(t, "off" if round(t, 3) in off else "auto") for t, s in found] +
                      [(t, "manual") for t in manual])
        shown, pending = cuts, set()
        if fast:
            # without re-encoding a piece can only start on a keyframe, and only on a clean one (not an
            # open GOP's): each cut moves to the next such keyframe, or is lost when there is none
            shown = []
            for t, kind in cuts:
                i = bisect.bisect_left(keyframes, t - 1e-6)
                while i < len(keyframes) and gop.get(round(keyframes[i], 3)) is False:
                    i += 1
                if i < len(keyframes) and keyframes[i] < duration:
                    k = keyframes[i]
                    if kind != "off" and round(k, 3) not in gop:
                        pending.add(k)
                    shown.append((k, kind))
                else:
                    shown.append((t, "off" if kind == "off" else "lost"))
        bounds = [0.0] + sorted({t for t, k in shown if k in ("auto", "manual") and 0 < t < duration}) + [duration]
        pieces = [(a, b) for a, b in zip(bounds, bounds[1:]) if b > a]
        lost = sum(1 for t, k in shown if k == "lost")
        idle(self._cuts_ready, gen, threshold, cuts, shown, pieces, sorted(pending), lost)

    def _cuts_ready(self, gen, threshold, cuts, shown, pieces, pending, lost):
        if gen != self.compute_gen or self.closing:
            return  # settings changed since; a newer answer is coming
        self.cuts, self.lost, self.gop_pending = cuts, lost, pending
        self.graph.threshold = threshold
        self.graph.cuts = shown
        self.graph.queue_draw()
        if pieces != self.pieces:
            self._set_pieces(pieces)
        if pending and self.analysed and self._fast():
            self._check_keyframes(pending)
        self._update_status()

    def _check_keyframes(self, keys):
        """ have the keyframe worker find out which of `keys` are clean places to cut without re-encoding """
        keys = [k for k in keys if k not in self.gop_asked]
        if not keys:
            return
        self.gop_asked.update(keys)
        with self.gop_lock:
            self.gop_queue.extend(keys)
        self.gop_worker.request(self._run_keyframe_checks)

    def _run_keyframe_checks(self):
        """ in the keyframe worker: check everything queued (a later request may replace an earlier one
        in the worker, so the work is in the queue rather than in the request) """
        src, caps, eps = self.src, self.caps, 0.25 / self.fps
        while True:
            with self.gop_lock:
                keys, self.gop_queue = self.gop_queue, []
            if not keys:
                return
            try:
                found = gop_check(caps, src, keys, self.gop_job, eps)
            except UserError as e:
                log("couldn't check keyframes:", e)
                found = {k: True for k in keys}
            with self.data.lock:
                self.data.gop.update({round(k, 3): ok for k, ok in found.items()})
            idle(self._keyframes_checked, keys)

    def _keyframes_checked(self, keys):
        self.gop_asked.difference_update(keys)
        self._schedule_recompute(0)

    def _fast(self):
        return self.mode_drop.get_selected() == 1

    def _snap(self, t):
        """ the analysed frame nearest t """
        times = self.data.times  # only ever appended to, so reading it here is safe
        if not times:
            return t
        k = bisect.bisect_left(times, t)
        near = [i for i in (k - 1, k) if 0 <= i < len(times)]
        return times[min(near, key=lambda i: abs(times[i] - t))]

    def _frame_before(self, t):
        times = self.data.times
        k = bisect.bisect_left(times, t - 1e-6)
        return times[k - 1] if k > 0 else max(0.0, t - 1 / self.fps)

    def _on_graph_click(self, t, index):
        if self.split_job is not None or self.src is None:
            return
        if index is not None and index < len(self.cuts):
            ct, kind = self.cuts[index]
            if kind == "manual":
                self.manual = [m for m in self.manual if m != ct]
            elif kind == "off":
                self.off.discard(round(ct, 3))
            else:
                self.off.add(round(ct, 3))
        else:
            t = self._snap(t)
            if 0 < t < self.duration and t not in self.manual:
                self.manual.append(t)
        self._schedule_recompute(0)

    # ----- the preview pictures

    def _on_hover(self, t, index):
        if t is None:
            if self.selected is not None:
                self._show_piece(self.selected)
            return
        if index is not None and index < len(self.graph.cuts):
            ct, kind = self.graph.cuts[index]
            what = {"auto": "found cut", "off": "cut left out", "manual": "cut you added",
                    "lost": "cut that needs re-encoding"}[kind]
            self._show_frames([(self._frame_before(ct), "Before the {} · {}".format(what, fmt_time(ct))),
                               (ct, "After the {}".format(what))])
        else:
            self._show_frames([(self._snap(t), fmt_time(t))])

    def _show_piece(self, piece):
        a, b = piece
        last = self._frame_before(b)
        self._show_frames([(a, "First frame · {}".format(fmt_time(a))), (last, "Last frame · {}".format(fmt_time(last)))])

    def _show_frames(self, frames):
        """ show [(time, caption)] (one or two) in the big pictures, fetching what isn't cached """
        if self.src is None:
            return
        for i in range(2):
            visible = i < len(frames)
            self.pv_pics[i].get_parent().set_visible(visible)
            if not visible:
                self.pv_pics[i].set_paintable(None)
                self.pv_caps[i].set_text("")
                continue
            t, caption = frames[i]
            self.pv_caps[i].set_text(caption)
            k = round(t, 3)
            tex = self.big.get(k) or self.small.get(k)
            if tex is None:
                data = self.data.pic(k)  # the analysis' small one, until the sharp one comes
                tex = rgb_texture(*split_thumb_size(self.src), data) if data else None
            self.pv_pics[i].set_paintable(tex)
        missing = [t for t, c in frames if round(t, 3) not in self.big]
        if missing:
            src, caps = self.src, self.caps
            th = 540
            tw = max(2, int(th * src['width'] * float(src['sar']) / src['height']))

            def fetch():
                for t in missing:
                    try:
                        data = extract_rgb(caps, src['path'], src['video_index'], t, tw, th, Job(),
                                           color=src.get('color'))
                    except UserError:
                        continue
                    idle(self._big_ready, t, tw, th, data, frames)
            self.preview_worker.request(fetch)

    def _big_ready(self, t, tw, th, data, frames):
        k = round(t, 3)
        self.big[k] = rgb_texture(tw, th, data)
        while len(self.big) > 24:  # keep the latest few
            self.big.popitem(last=False)
        for i, (ft, caption) in enumerate(frames):
            if abs(ft - t) < 1e-6 and self.pv_caps[i].get_text() == caption:
                self.pv_pics[i].set_paintable(self.big[k])

    # ----- the list of pieces

    @staticmethod
    def _key(piece):
        return round(piece[0], 3), round(piece[1], 3)

    def _set_pieces(self, pieces):
        """ new pieces: the list's items are replaced (reused where a piece is unchanged); GTK then makes
        rows only for those on screen """
        old = self.pieces
        self.pieces = pieces
        # only the part that differs is replaced (while the analysis runs, that is usually just the end)
        head = 0
        while head < min(len(old), len(pieces)) and old[head] == pieces[head]:
            head += 1
        tail = 0
        while tail < min(len(old), len(pieces)) - head and old[-1 - tail] == pieces[-1 - tail]:
            tail += 1
        items = []
        for i, p in enumerate(pieces[head:len(pieces) - tail], head):
            item = self.items.get(p) or PieceItem(p)
            item.number = i + 1
            items.append(item)
        if tail and len(pieces) != len(old):  # the pieces after the change have new numbers
            for i in range(len(pieces) - tail, len(pieces)):
                self.items[pieces[i]].number = i + 1
        keep = set(pieces)
        self.items = {p: item for p, item in self.items.items() if p in keep}
        self.items.update((item.piece, item) for item in items)
        self.splicing = True
        try:
            self.store.splice(head, len(old) - head - tail, items)
            if tail and len(pieces) != len(old):
                # their rows show the numbers: re-made by telling the list these items changed
                self.store.items_changed(len(pieces) - tail, tail, tail)
            pos = pieces.index(self.selected) if self.selected in self.items else Gtk.INVALID_LIST_POSITION
            self.selection.set_selected(pos)
        finally:
            self.splicing = False
        if self.selected not in self.items:
            self._piece_selected()
        self._update_names()

    def _row_setup(self, factory, li):
        box = Gtk.Box(spacing=10, margin_top=4, margin_bottom=4, margin_start=8, margin_end=8)
        box.item, box.binding = None, False
        box.check = Gtk.CheckButton(valign=Gtk.Align.CENTER, tooltip_text="Save this piece")
        box.check.connect("toggled", lambda b, box=box: box.item is not None and not box.binding and
                          self._toggle_piece(box.item.piece, b.get_active()))
        box.append(box.check)
        box.pic = Gtk.Picture(can_shrink=True, width_request=96, height_request=54)
        set_picture_fit(box.pic, cover=False)
        box.pic.add_css_class("thumb")
        box.append(box.pic)
        texts = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=2, hexpand=True, valign=Gtk.Align.CENTER)
        box.title = label("")
        box.name = label("", css="subtitle", ellipsize=Pango.EllipsizeMode.MIDDLE)
        texts.append(box.title)
        texts.append(box.name)
        box.append(texts)
        box.status = label("", css="subtitle")
        box.append(box.status)
        li.set_child(box)

    def _row_bind(self, factory, li):
        box, item = li.get_child(), li.get_item()
        box.item = item
        a, b = item.piece
        self.bound[item.piece] = box
        box.binding = True
        box.check.set_active(self._key(item.piece) not in self.skipped)
        box.binding = False
        box.title.set_markup("<b>Piece {}</b>   {} – {}   ({})".format(item.number, fmt_time(a), fmt_time(b),
                                                                       fmt_time(b - a)))
        box.name.set_text(self.names.get(item.piece, "not saved"))
        box.status.set_text(item.status)
        box.pic.set_paintable(self._small_texture(a))

    def _row_unbind(self, factory, li):
        box = li.get_child()
        if box.item is not None and self.bound.get(box.item.piece) is box:
            del self.bound[box.item.piece]
        box.item = None

    def _toggle_piece(self, piece, on):
        if on:
            self.skipped.discard(self._key(piece))
        else:
            self.skipped.add(self._key(piece))
        self._update_names()

    def _piece_names(self):
        prefix = self.name_entry.get_text().strip()
        ext = self.exts[self.ext_drop.get_selected()]
        kept = [p for p in self.pieces if self._key(p) not in self.skipped]
        digits = max(2, len(str(len(kept))))
        return {p: "{}{:0{}d}{}".format(prefix, n, digits, ext) for n, p in enumerate(kept, 1)}

    def _update_names(self):
        self.names = self._piece_names()
        for piece, box in self.bound.items():
            box.name.set_text(self.names.get(piece, "not saved"))
        self._update_status()

    def _piece_selected(self):
        if self.splicing:
            return
        item = self.selection.get_selected_item()
        self.selected = item.piece if item is not None else None
        self.graph.selected = self.selected
        self.graph.queue_draw()
        if self.selected is not None:
            self._show_piece(self.selected)

    def _small_texture(self, t):
        """ the list picture of the frame at t, if there is one yet; otherwise it is asked for """
        k = round(t, 3)
        tex = self.small.get(k)
        if tex is not None:
            self.small.move_to_end(k)
            return tex
        data = self.data.pic(k)  # the analysis brings pictures of the cuts it finds
        if data is not None:
            return self._keep_small(k, rgb_texture(*split_thumb_size(self.src), data))
        if (self.analysed or t == 0) and k not in self.thumb_jobs and self.src is not None:
            src, caps = self.src, self.caps
            th = 108
            tw = max(2, int(th * src['width'] * float(src['sar']) / src['height']))

            def work(job):
                try:
                    data = extract_rgb(caps, src['path'], src['video_index'], t, tw, th, job, background=True,
                                       color=src.get('color'))
                except UserError:
                    return
                idle(self._thumb_ready, k, tw, th, data)
            self.thumb_jobs[k] = self.app.light.submit(work, priority=6, name="split thumbnail")
        return None

    def _keep_small(self, k, tex):
        self.small[k] = tex
        while len(self.small) > self.SMALL_KEEP:
            self.small.popitem(last=False)
        return tex

    def _thumb_ready(self, k, tw, th, data):
        self.thumb_jobs.pop(k, None)
        tex = self._keep_small(k, rgb_texture(tw, th, data))
        for piece, box in self.bound.items():
            if round(piece[0], 3) == k:
                box.pic.set_paintable(tex)

    def _set_row_status(self, piece, text):
        item = self.items.get(piece)
        if item is not None:
            item.status = text
        box = self.bound.get(piece)
        if box is not None:
            box.status.set_text(text)

    # ----- settings

    def _update_dir(self):
        show_folder(self.dir_btn, self.out_dir, os.path.dirname(os.path.abspath(self.path)))

    def _choose_folder(self):
        def chosen(path):
            self.out_dir = path
            self._update_dir()
        if hasattr(Gtk, "FileDialog"):
            dlg = Gtk.FileDialog(title="Save the pieces in", modal=True)
            dlg.set_initial_folder(Gio.File.new_for_path(self.out_dir))

            def done(d, res):
                try:
                    f = d.select_folder_finish(res)
                except GLib.Error:
                    return
                if f and f.get_path():
                    chosen(f.get_path())
            dlg.select_folder(self, None, done)
        else:
            dlg = Gtk.FileChooserNative.new("Save the pieces in", self, Gtk.FileChooserAction.SELECT_FOLDER,
                                            "Select", "Cancel")

            def response(d, r):
                if r == Gtk.ResponseType.ACCEPT and d.get_file() and d.get_file().get_path():
                    chosen(d.get_file().get_path())
                self._native = None
            dlg.connect("response", response)
            self._native = dlg
            dlg.show()

    def _mode_changed(self):
        exact = self.mode_drop.get_selected() == 0
        self.quality_label.set_visible(exact)
        self.crf_spin.set_visible(exact)
        if self.src is not None:
            self._schedule_recompute(0)  # the pieces move to keyframes, or back

    def _update_status(self):
        if self.split_job is not None or self.src is None:
            return
        kept = len(self.names)
        cuts = sum(1 for t, k in self.cuts if k != "off")
        text = "{} cut{} · {} piece{}, {} to save".format(cuts, "" if cuts == 1 else "s", len(self.pieces),
                                                       "" if len(self.pieces) == 1 else "s", kept)
        checking = bool(self.gop_pending) and self._fast()
        if not self.analysed:
            text = "Looking for cuts… {} so far · {}".format(fmt_time(self.graph.reached, False), text)
        elif checking:
            text = "Checking {} keyframe{}… · {}".format(len(self.gop_pending), "" if len(self.gop_pending) == 1
                                                         else "s", text)
        if self.lost and self._fast():
            text += " · {} cut{} can't be made without re-encoding (red)".format(self.lost, "" if self.lost == 1
                                                                                 else "s")
        self.status.set_text(text)
        ok = self.analysed and bool(self.data.times) and kept > 0 and not checking and \
            (len(self.pieces) > 1 or kept < len(self.pieces))
        self.split_btn.set_sensitive(ok)
        self.split_btn.set_tooltip_text(None if ok else "Still looking for cuts…" if not self.analysed else
                                        "Still checking keyframes…" if checking else
                                        "There is nothing to split: add a cut, or tick a piece")

    # ----- saving the pieces

    def start_split(self):
        if self.split_job is not None or not self.analysed:
            return
        prefix = self.name_entry.get_text().strip()
        if not prefix or "/" in prefix:
            message_dialog(self, "Invalid name", "Type a name for the pieces (without “/”).")
            return
        if not os.path.isdir(self.out_dir) or not os.access(self.out_dir, os.W_OK):
            message_dialog(self, "Can't save there", "The folder {} doesn't exist or isn't writable. Choose "
                           "another folder.".format(self.out_dir))
            return
        names = self._piece_names()
        targets = [(p, os.path.join(self.out_dir, names[p])) for p in self.pieces if p in names]
        if any(os.path.abspath(t) == os.path.abspath(self.path) for p, t in targets):
            message_dialog(self, "That would replace the video", "A piece would be saved over the video being "
                           "split. Choose another name.")
            return
        exist = [t for p, t in targets if os.path.exists(t)]
        if exist:
            message_dialog(self, "Replace existing files?", "{} of the pieces already exist{} ({}). Replace {}?"
                           .format(len(exist), "s" if len(exist) == 1 else "", os.path.basename(exist[0]) +
                                   (", …" if len(exist) > 1 else ""), "it" if len(exist) == 1 else "them"),
                           kind="question", buttons=[("Cancel", False, None), ("Replace", True, "destructive")],
                           on_response=lambda r: r and self._split(targets))
            return
        self._split(targets)

    def _set_busy(self, busy):
        for w in (self.threshold_scale, self.min_spin, self.name_entry, self.ext_drop, self.dir_btn,
                  self.mode_drop, self.crf_spin, self.piece_view):
            w.set_sensitive(not busy)
        self.progress.set_visible(busy)
        self.progress.set_fraction(0)
        self.cancel_btn.set_visible(busy)
        self.split_btn.set_visible(not busy)

    def _split(self, targets):
        remove_stale_partials(self.out_dir)
        exact = not self._fast()
        ext = self.exts[self.ext_drop.get_selected()]
        s = RenderSettings(round_up_even(self.src['width']), round_up_even(self.src['height']),
                           Fraction(self.fps).limit_denominator(1001), crf=int(self.crf_spin.get_value()), ext=ext)
        # pieces of one video are all the same kind of HDR: kept as HDR when this ffmpeg can
        s.hdr = hdr_plan(self.caps, [self.src['color']], True, ext)[0]
        self.split_job = Job(name="split")
        self.result_paths = []
        self.folder_btn.set_visible(False)
        self._set_busy(True)
        wanted = dict(targets)
        for piece in self.pieces:
            self._set_row_status(piece, "waiting…" if piece in wanted else "")
        self.status.set_text("Saving {} piece{}…".format(len(targets), "" if len(targets) == 1 else "s"))
        # the thread gets its own copies: nothing it reads changes under it
        threading.Thread(target=self._split_thread, args=(self.split_job, targets, list(self.pieces), exact, s),
                         daemon=True, name="split").start()

    def _split_thread(self, job, targets, pieces, exact, s):
        err = None
        try:
            if exact:
                self._exact_split(job, targets, pieces, s)
            else:
                self._copy_split(job, targets, pieces)
        except Cancelled:
            err = "cancelled"
        except UserError as e:
            err = e
        except OSError as e:
            err = UserError("Couldn't save the pieces: {}".format(e.strerror or e))
        except Exception as e:
            report_exception(*sys.exc_info(), context="split")
            err = UserError(str(e))
        finally:
            self._remove_partials()
        idle(self._split_done, err, len(targets))

    def _exact_split(self, job, targets, pieces, s):
        """ re-encode the kept pieces: one ffmpeg run for each stretch of consecutive kept pieces, so the
        video is read through once, without seeking to every cut """
        wanted = dict(targets)
        runs, run = [], []
        for piece in pieces:
            if piece in wanted:
                run.append(piece)
            elif run:
                runs.append(run)
                run = []
        if run:
            runs.append(run)
        total = sum(b - a for a, b in wanted) or 1.0
        done = 0.0
        eps = 0.25 / self.fps
        missing = []
        for k, run in enumerate(runs):
            start, end = run[0][0], run[-1][1]
            tag = ".split-{}-{}-{}".format(os.getpid(), int(time.time()), k)
            name = tag + "-%04d.partial-{}{}".format(os.getpid(), s.ext)
            pattern = os.path.join(self.out_dir.replace("%", "%%"), name)
            made = lambda i, name=name: os.path.join(self.out_dir, name.replace("%04d", "{:04d}".format(i)))
            for i in range(1, len(run) + 1):
                self.partials.add(made(i))
            cmd = split_command(self.caps, self.src, (start, end), end >= pieces[-1][1],
                                [p[0] for p in run[1:]], s, pattern, eps)
            ends = [p[1] - start for p in run]

            def progress(f, run=run, ends=ends, length=end - start, done=done):
                at = f * length
                current = min(bisect.bisect_right(ends, at), len(run) - 1)
                idle(self._run_progress, run, current, at, (done + at) / total)
            job.run_progress(cmd, end - start, progress, background=True)
            for i, piece in enumerate(run, 1):
                if os.path.exists(made(i)):
                    os.replace(made(i), wanted[piece])
                    self.partials.discard(made(i))
                    idle(self._piece_saved, piece, wanted[piece])
                else:
                    missing.append(os.path.basename(wanted[piece]))
                    idle(self._set_row_status, piece, "✗ not made")
            done += end - start
        if missing:
            raise UserError("{} of the pieces weren't made: {}.".format(len(missing), ", ".join(missing[:5]) +
                                                                       (", …" if len(missing) > 5 else "")),
                            "ffmpeg finished without an error but didn't write these files. The others "
                            "were saved.")

    def _run_progress(self, run, current, at, overall):
        """ in a stretch being encoded: the pieces before `current` are done, that one is under way """
        for i, piece in enumerate(run):
            if i < current:
                self._set_row_status(piece, "✓ encoded")
            elif i == current:
                length = piece[1] - piece[0]
                f = (at - (piece[0] - run[0][0])) / length if length > 0 else 1
                self._set_row_status(piece, "{} %".format(int(min(1, max(0, f)) * 100)))
        self.progress.set_fraction(overall)

    def _copy_split(self, job, targets, pieces):
        """ copy each kept piece without re-encoding; the pieces start on clean keyframes already """
        times = self.data.snapshot()[0]
        total = sum(b - a for (a, b), t in targets) or 1.0
        done = 0.0
        eps = 0.25 / self.fps
        for piece, target in targets:
            folder, name = os.path.split(target)
            stem, ext = os.path.splitext(name)
            partial = os.path.join(folder, ".{}.partial-{}{}".format(stem, os.getpid(), ext))
            self.partials.add(partial)
            length = piece[1] - piece[0]
            frames = bisect.bisect_left(times, piece[1] - eps) - bisect.bisect_left(times, piece[0] - eps)
            cmd = copy_split_command(self.caps, self.src, piece, piece[1] >= pieces[-1][1], partial, eps, frames)
            job.run_progress(cmd, length, lambda f, piece=piece, length=length, done=done:
                             idle(self._split_progress, piece, f, (done + f * length) / total), background=True)
            if not os.path.exists(partial):
                raise UserError("{} wasn't made.".format(os.path.basename(target)),
                                "ffmpeg finished without an error but didn't write the file.")
            os.replace(partial, target)
            self.partials.discard(partial)
            done += length
            idle(self._piece_saved, piece, target)

    def _remove_partials(self):
        for p in list(self.partials):
            try:
                os.remove(p)
            except OSError:
                pass
            self.partials.discard(p)

    def _split_progress(self, piece, f, overall):
        self._set_row_status(piece, "{} %".format(int(f * 100)))
        self.progress.set_fraction(overall)

    def _piece_saved(self, piece, target):
        self.result_paths.append(target)
        self._set_row_status(piece, "✓ saved")

    def _split_done(self, err, count):
        self.split_job = None
        if self.closing:  # stopped by closing the window
            self.close()
            return
        self._set_busy(False)
        for piece, item in self.items.items():  # pieces of an unfinished stretch were removed with it
            if item.status not in ("✓ saved", "✗ not made"):
                self._set_row_status(piece, "")
        saved = len(self.result_paths)
        if saved:
            self.folder_btn.set_visible(True)
        if err == "cancelled":
            self.status.set_text("Stopped. {} of {} pieces were saved.".format(saved, count))
        elif err is not None:
            self.status.set_text("Failed: {}".format(str(err).splitlines()[0] if str(err) else "error"))
            message_dialog(self, "The video couldn't be split", str(err), getattr(err, "details", None))
        else:
            self.status.set_text("Saved {} piece{}.".format(saved, "" if saved == 1 else "s"))
            if self.app.split_only and self.app.from_nautilus:
                self.app.notify("Video split", "{} pieces of {}".format(saved, os.path.basename(self.path)))
                self.close()
                return
            if not self.is_active():
                self.app.notify("Video split", "{} pieces of {}".format(saved, os.path.basename(self.path)))

    # ----- closing

    def _on_close_request(self, *_):
        if self.split_job is not None:
            def answer(r):
                if r and self.split_job is not None:
                    self.closing = True
                    self.split_job.cancel()
            message_dialog(self, "Stop splitting?", "The pieces already saved are kept; the ones still being "
                           "made are removed.", kind="question",
                           buttons=[("Keep going", False, None), ("Stop", True, "destructive")], on_response=answer)
            return True
        self.dispose_work()
        return False

    def dispose_work(self):
        self.closing = True
        for job in [self.analysis_job, self.gop_job] + list(self.thumb_jobs.values()):
            if job is not None:
                job.cancel()
        for worker in (self.preview_worker, self.cut_worker, self.gop_worker):
            worker.stop()
        if self.recompute_timer:
            GLib.source_remove(self.recompute_timer)
            self.recompute_timer = None
        self.app.split_windows.discard(self)


# ---------------------------------------------------------------- application

BaseApp = Adw.Application if Adw is not None else Gtk.Application


class App(BaseApp):
    def __init__(self, paths, notes, from_nautilus=False, split_only=False):
        super().__init__(application_id=APP_ID, flags=Gio.ApplicationFlags.NON_UNIQUE)
        self.paths, self.notes = paths, notes
        self.from_nautilus = from_nautilus  # then the app closes once the video is saved
        self.split_only = split_only  # only the split windows, one per video given
        self.split_windows = set()
        self.caps = Caps()
        self.caps_known = threading.Event()
        self.light = JobQueue("light", max(2, min(8, (os.cpu_count() or 2))))
        self.heavy = JobQueue("heavy", 2)
        self.window = None

    def do_startup(self):
        BaseApp.do_startup(self)
        global _gui_error_handler
        _gui_error_handler = ErrorCollector(self)
        provider = Gtk.CssProvider()
        load_css(provider, CSS)
        Gtk.StyleContext.add_provider_for_display(Gdk.Display.get_default(), provider,
                                                  Gtk.STYLE_PROVIDER_PRIORITY_APPLICATION)
        # quit cleanly (stopping ffmpeg, removing temporary files) when asked to by a signal too
        for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
            GLib.unix_signal_add(GLib.PRIORITY_DEFAULT, sig, lambda: (self.quit(), False)[1])

    def do_activate(self):
        if self.window is not None:
            self.window.present()
            return
        if self.split_only and not self.split_windows:
            self.light.submit(self._check_caps, priority=-1, name="caps")
            videos = [p for p in self.paths if os.path.splitext(p)[1].lower() not in IMAGE_EXTS]
            if not videos:
                # nothing given: ask for the video, keeping the app alive meanwhile
                self.hold()
                pick_video(None, "Split which video?", lambda path: (path and self.open_split(path),
                                                                     self.release()))
            for path in videos:
                self.open_split(path)
            for note in self.notes:
                log(note)
            return
        self.window = MainWindow(self)
        self.window.present()
        for note in self.notes:
            self.window.add_banner("warning", note)
        self.window.add_paths(self.paths)
        self.light.submit(self._check_caps, priority=-1, name="caps")
        self.light.submit(lambda job: remove_stale_temporary_files(), priority=9, name="cleanup")

    def _check_caps(self, job):
        try:
            self.caps.check(job)
        finally:
            self.caps_known.set()
        log("ffmpeg:", self.caps.describe().replace("\n", "; "))
        if self.window is not None:
            idle(self.window.caps_ready)
        elif not self.caps.ok:
            idle(lambda: [message_dialog(w, "ffmpeg isn't working", "\n\n".join(m for k, m, d in self.caps.problems))
                          for w in list(self.split_windows)[:1]])

    def open_split(self, path, parent=None):
        win = SplitWindow(self, path, parent)
        win.present()
        return win

    def do_shutdown(self):
        kill_all_children()  # also stops anything new from starting
        remove_session_dir()
        for w in list(self.split_windows):
            w._remove_partials()
        if self.window is not None and self.window.partial_path:
            try:
                os.remove(self.window.partial_path)
            except OSError:
                pass
        BaseApp.do_shutdown(self)

    def notify(self, title, body):
        # notify-send first: GLib's notifications can fail silently for an app without a .desktop file
        notify = shutil.which("notify-send")
        try:
            if notify:
                # not spawn(): it must survive the app closing straight after a save
                subprocess.Popen([notify, "-a", APP_NAME, title, body], stdin=subprocess.DEVNULL,
                                 stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)
                return
            n = Gio.Notification.new(title)
            n.set_body(body)
            self.send_notification(None, n)
        except Exception as e:
            log("notification failed:", e)

    # ----- stabilization work shared by the editor and the render

    def request_stab(self, c, priority=3):
        """ start the vid.stab analysis for a clip in the background, if it is needed """
        if not c.stab_on:
            return
        if self.caps.stab_method != "vidstab":
            c.stab_state = 'ready'
            c.emit("stab")
            return
        try:
            spec = stab_analysis_spec(c)
        except (UserError, Cancelled) as e:
            c.stab_state, c.stab_error = 'error', str(e)
            c.emit("stab")
            return
        if os.path.exists(spec['trf']):
            c.stab_state, c.stab_progress = 'ready', 1.0
            c.emit("stab")
            return
        job = c.stab_job
        if job is not None and not job.cancelled and getattr(job, "key", None) == spec['key']:
            return
        self.cancel_stab(c)
        c.stab_state, c.stab_progress, c.stab_error = 'analyzing', 0.0, None
        caps = self.caps

        def progress(f):
            if c.stab_job is job_ref[0]:
                c.stab_progress = f
                c.emit("stab")

        def work(job):
            try:
                run_stab_analysis(caps, spec, job, lambda f: idle(progress, f))
                idle(done, job, None)
            except UserError as e:
                idle(done, job, e)

        def done(job, err):
            if c.stab_job is not job:
                return
            c.stab_job = None
            if err:
                c.stab_state, c.stab_error = 'error', str(err)
                log("stabilization analysis failed", c.path, err, err.details or "")
            else:
                c.stab_state, c.stab_progress = 'ready', 1.0
            c.emit("stab")
        job_ref = [None]
        c.stab_job = job_ref[0] = self.heavy.submit(work, priority, name="vidstabdetect")
        c.stab_job.key = spec['key']
        c.emit("stab")

    @staticmethod
    def drop_proxy(c):
        if c.proxy:
            try:
                os.remove(c.proxy['path'])
            except OSError:
                pass
        c.proxy, c.proxy_state = None, 'none'

    def _set_proxy(self, c, spec):
        if c.proxy and c.proxy['path'] != spec['out']:
            self.drop_proxy(c)  # the old one is out of date; it only takes up RAM
        c.proxy = {k: spec[k] for k in ('key', 'width', 'height', 'start')}
        c.proxy['path'] = spec['out']
        c.proxy_state = 'ready'

    def cancel_stab(self, c):
        for attr in ("stab_job", "proxy_job"):
            job = getattr(c, attr)
            if job is not None:
                job.cancel()
                setattr(c, attr, None)
        if c.stab_state == 'analyzing':
            c.stab_state = 'off'
        if c.proxy_state == 'rendering':
            c.proxy_state = 'none'

    def request_proxy(self, c):
        """ make the stabilized preview of the clip (after the analysis, if needed) """
        if not c.stab_on or self.caps.stab_method is None:
            return
        try:
            spec = proxy_spec(self.caps, c)
        except (UserError, Cancelled) as e:
            c.proxy_state = 'error'
            log("no stabilized preview:", e)
            return
        if c.proxy and c.proxy['key'] == spec['key'] and os.path.exists(spec['out']):
            c.proxy_state = 'ready'
            return
        if os.path.exists(spec['out']):
            self._set_proxy(c, spec)
            c.emit("proxy")
            return
        if c.proxy_state == 'ready':
            c.proxy_state = 'none'  # the settings or the trim changed since it was made
        if spec['analysis'] and not os.path.exists(spec['analysis']['trf']):
            self.request_stab(c, priority=1)
            return  # the "stab" event brings us back here when the analysis is done
        job = c.proxy_job
        if job is not None and not job.cancelled and getattr(job, "key", None) == spec['key']:
            return
        if job is not None:
            job.cancel()
        c.proxy_state, c.proxy_progress = 'rendering', 0.0
        caps = self.caps

        def work(job):
            try:
                render_proxy(caps, spec, job, lambda f: idle(progress, job, f))
                idle(done, job, None)
            except UserError as e:
                idle(done, job, e)

        def progress(job, f):
            if c.proxy_job is job:
                c.proxy_progress = f
                c.emit("proxy")

        def done(job, err):
            if c.proxy_job is not job:
                return
            c.proxy_job = None
            if err:
                c.proxy_state = 'error'
                log("stabilized preview failed", c.path, err, err.details or "")
            else:
                self._set_proxy(c, spec)
            c.emit("proxy")
        c.proxy_job = self.heavy.submit(work, 1, name="proxy")
        c.proxy_job.key = spec['key']
        c.emit("proxy")


def main():
    try:
        paths, notes = collect_inputs(ARGS)
    except Exception as e:
        paths, notes = [], ["Couldn't read the selected files: {}".format(e)]
        log("collect_inputs failed", traceback.format_exc())
    log("start", VERSION, "with", len(paths), "files; python", sys.version.split()[0])
    app = App(paths, notes, started_from_nautilus(), split_only=SPLIT_MODE)
    try:
        return app.run([])
    finally:
        kill_all_children()
        remove_session_dir()


if __name__ == "__main__":
    sys.exit(main())
