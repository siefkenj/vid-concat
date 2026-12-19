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
import enum
import json
import math
import glob
import time
import heapq
import bisect
import shlex
import shutil
import difflib
import signal
import hashlib
import unicodedata
import tempfile
import itertools
import threading
import traceback
import subprocess
import collections
import dataclasses
from collections import deque
from fractions import Fraction

APP_NAME = "Vid Combine"
APP_ID = "io.github.vidcombine.CombineVideos"
VERSION = "2.76"  # a minor bump for every change
TITLE = "{} ({})".format(APP_NAME, VERSION)  # the main window's title
# the output sizes offered after the clips' own (in the Auto menu): a few landscape, a few portrait
COMMON_SIZES = [(3840, 2160, "4K"), (1920, 1080, "1080p"), (1280, 720, "720p"),
                (1080, 1920, "1080p portrait"), (720, 1280, "720p portrait")]
# nothing is kept here any more (everything temporary is in RAM, see session_dir, and messages go to the
# console); earlier versions left a log and temporary files, which are removed at start-up
OLD_CACHE_DIR = os.path.join(os.environ.get("XDG_CACHE_HOME") or os.path.expanduser("~/.cache"), "vid-combine")
OUTPUT_EXTS = (".mkv",)  # (Matroska holds any codec, sound and subtitles)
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
    "opencv": [
        ("gentoo", 'emerge --ask media-libs/opencv   (with USE="python contrib")'),
        ("debian", "sudo apt install python3-opencv"),
        ("fedora", "sudo dnf install python3-opencv"),
        ("arch", "sudo pacman -S python-opencv"),
        ("other", "pip install --user opencv-contrib-python"),
    ],
    "media": [
        ("gentoo", 'enable the "gstreamer" USE flag for gui-libs/gtk and\n'
                   '  emerge --ask media-plugins/gst-plugins-meta media-plugins/gst-plugins-libav'),
        ("debian", "sudo apt install libgtk-4-media-gstreamer gstreamer1.0-plugins-good gstreamer1.0-libav"),
        ("fedora", "sudo dnf install gstreamer1-plugins-good gstreamer1-plugin-libav"),
        ("arch", "sudo pacman -S gst-plugins-good gst-libav"),
    ],
    # GStreamer can play the file but not decode its picture (AV1, often): it would play only the sound
    "codecs": [
        ("debian", "sudo apt install gstreamer1.0-plugins-bad gstreamer1.0-libav"),
        ("other", "the GStreamer plugins that decode it, e.g. from gst-plugins-bad (AV1: aom), "
                  "gst-plugins-rs (AV1: dav1d) or gst-libav"),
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
    kw.setdefault("stdin", subprocess.DEVNULL)
    try:
        p = subprocess.Popen(cmd, **kw)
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

    def run(self, cmd, timeout=None, background=False, cwd=None):
        """ run cmd (in the folder cwd) and return (stdout bytes, stderr text); raise UserError on failure """
        p = self.popen(cmd, background, stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=cwd)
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
    """ a single worker thread that only ever runs the most recently requested task: fn(job), whose
    processes are started with that Job. A task asked for while another runs waits for it, unless
    cancel_superseded: then the running one is cancelled (its ffmpeg killed), for tasks whose result
    nobody wants once a newer one is asked for. stop() always cancels the running task. """
    def __init__(self, name, cancel_superseded=False):
        self._cv = threading.Condition()
        self._task = None
        self._running = None  # the Job of the task running
        self._stopped = False
        self._name = name
        self._cancel_superseded = cancel_superseded
        threading.Thread(target=self._loop, daemon=True, name=name).start()

    def request(self, fn):
        with self._cv:
            self._task = fn
            running = self._running if self._cancel_superseded else None
            self._cv.notify()
        if running is not None:
            running.cancel()

    def stop(self):
        with self._cv:
            self._stopped = True
            self._task = None
            running = self._running
            self._cv.notify()
        if running is not None:
            running.cancel()

    def _loop(self):
        while True:
            with self._cv:
                while self._task is None and not self._stopped:
                    self._cv.wait()
                if self._stopped:
                    return
                fn, self._task = self._task, None
                job = self._running = Job(name=self._name)
            try:
                fn(job)
            except Cancelled:
                pass
            except Exception:
                report_exception(*sys.exc_info(), context=self._name)
            finally:
                with self._cv:
                    self._running = None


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


# ---------------------------------------------------------------- times as frame numbers

class Units:
    """ how the time boxes show a time, and read a bare whole number typed in them: as seconds, or (frames) as
    a frame number. App-wide: the Time / Frames switch in the main window's title bar sets it. """
    frames = False


def frame_at(t, fps, table=None):
    """ the number (from 0) of the frame shown at t: the first one starting at or after it, as an accurate seek
    to t gives. `table`, the video's FrameTable once it has been read, makes it exact; else it goes by `fps`. """
    if table is not None and len(table):
        return table.at(t)
    return max(0, math.ceil(t * float(fps or 30) - 1e-3))


def frame_start(k, fps, table=None, end=None):
    """ when frame k starts; for k past the last frame in `table`, `end` (where the video ends) """
    if table is not None and len(table):
        k = min(max(k, 0), len(table))
        return table.times[k] if k < len(table) else (end if end is not None else table.times[-1])
    return max(0, k) / float(fps or 30)


def nearest_frame_start(t, fps, table=None, end=None):
    """ the start of the frame nearest t, or `end` (where the video ends) when that is nearer """
    if table is not None and len(table):
        k = table.at(t)
        near = [table.times[j] for j in (k - 1, k) if 0 <= j < len(table)] + ([end] if end is not None else [])
        return min(near, key=lambda x: abs(x - t))
    fps = float(fps or 30)
    return round(t * fps) / fps


_NUMBER = r"[0-9]+\.?[0-9]*|\.[0-9]+"


def read_time_text(text, fps, frames=False):
    """ what was typed in a time box, as (sign, amount, unit): unit "f" (a number of frames) or "s" (seconds);
    sign "+" or "-" for an amount to move by, else "". None if it isn't a time. It takes seconds (12.5, 12.5s),
    m:s and h:m:s (1:05.5, 0:01:05.5), a timecode h:m:s:frame (0:01:05:12) and a frame number (300f, f300).
    A bare whole number (no colon or decimal point) is a frame number when `frames`, else seconds. A comma
    does for a decimal point. """
    s = text.strip().lower().replace(" ", "").replace(",", ".")
    sign = ""
    if s[:1] in ("+", "-"):
        sign, s = s[0], s[1:]
    if not s:
        return None
    if s[0] == "f" or s[-1] == "f":
        body = s[1:] if s[0] == "f" else s[:-1]
        return (sign, int(body), "f") if re.fullmatch("[0-9]+", body) else None
    if s[-1] == "s":
        body = s[:-1]
        return (sign, float(body), "s") if re.fullmatch(_NUMBER, body) else None
    if ":" in s:
        parts = s.split(":")
        if len(parts) == 4:  # a timecode: its last part is the frame in that second
            if not all(re.fullmatch("[0-9]+", p) for p in parts):
                return None
            h, m, sec, f = (int(p) for p in parts)
            return sign, h * 3600 + m * 60 + sec + f / float(fps or 30), "s"
        *whole, last = parts
        if len(parts) > 3 or not all(re.fullmatch("[0-9]+", p) for p in whole) or not re.fullmatch(_NUMBER, last):
            return None
        v = 0
        for p in whole:
            v = v * 60 + int(p)
        return sign, v * 60 + float(last), "s"
    if not re.fullmatch(_NUMBER, s):
        return None
    if frames and "." not in s:
        return sign, int(s), "f"
    return sign, float(s), "s"


def time_from_text(text, fps, frames=False, table=None, end=None, current=None, length=False):
    """ the time in seconds that was typed in a time box (read_time_text), or None if it isn't one. A frame
    number is the time that frame starts (by `table`, the video's frame times, once read; past its last frame,
    `end`), another time the start of the nearest frame; an amount after + or - moves from `current`. A length
    (`length`) is not a place in the video: a number of frames is that many times 1 / fps, and isn't snapped. """
    got = read_time_text(text, fps, frames)
    if got is None or (got[0] and current is None):
        return None
    sign, amount, unit = got
    d = -1 if sign == "-" else 1
    if length:
        v = amount / float(fps or 30) if unit == "f" else amount
        return current + d * v if sign else v
    if unit == "f":
        return frame_start(frame_at(current, fps, table) + d * amount if sign else amount, fps, table, end)
    return nearest_frame_start(current + d * amount if sign else amount, fps, table, end)


def time_text(t, fps, frames=False, table=None, length=False, digits=2):
    """ a time as a time box shows it: in seconds, or (frames) as the number of the frame shown at it; a length
    (`length`) as a number of frames """
    if not frames:
        return "{:.{}f}".format(t, digits)
    return str(int(round(t * float(fps or 30)))) if length else str(frame_at(t, fps, table))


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
    """ a plain file name part: only ASCII letters, digits, single spaces, '.', '_', '-', '(' and ')', never
    starting with '-' (an option) or '.' (a hidden file), nor starting or ending with a space """
    text = unicodedata.normalize("NFKD", text).encode("ascii", "ignore").decode("ascii")
    text = re.sub(r"[^A-Za-z0-9._()\s-]+", "_", text)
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
        self.tracker = None  # the OpenCV tracker following an object uses, e.g. "CSRT (OpenCV 4.6.0)", or None
        self.tracker_problem = "not checked yet"  # why there is none
        self.tracker_checked = False  # (asked after the rest, check_tracker: only following an object needs it)
        self.mkv_default_mode = True  # whether the Matroska muxer has -default_mode (ffmpeg 4.4 and later)
        self.hw = {}  # hardware encoder -> True when a test encode worked, or why not (test_encoder); untested: absent

    @property
    def can_tonemap(self):
        """ whether HDR can be turned into SDR. The filters are built into every ffmpeg unless it was
        built without them, so this is assumed until ffmpeg has been asked (pictures can be wanted sooner). """
        return not self.checked or {"lut3d", "setparams"} <= self.filters

    def hdr_encoder(self):
        """ the encoder that can keep HDR (10 bits a sample), or None """
        for enc in HDR_ENCODERS:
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
    def can_follow(self):
        """ can a clip follow an object: track it (OpenCV) and move the frames to match (vid.stab)? """
        return self.tracker is not None and self.stab_method == "vidstab"

    def follow_problem(self):
        """ why a clip can't follow an object (None when it can), with how to fix it """
        if self.tracker is None:
            return ("Following an object needs OpenCV for Python ({}).\n{}"
                    .format(self.tracker_problem, install_hint("opencv")))
        if self.stab_method != "vidstab":
            return "Following an object needs ffmpeg with vid.stab.\n" + install_hint("vidstab")
        return None

    def check_tracker(self, job):
        """ ask a tracking process (track_worker_cmd) which tracker OpenCV has: it is loaded only there. This
        is apart from check, after it: loading OpenCV can be slow, and nothing else waits for it. OpenCV of
        this Python, or else the one downloaded into the tools' environment (Download OpenCV). """
        tracker, problem, python = None, None, None
        if os.environ.get("VIDCOMBINE_NO_OPENCV"):
            problem = "turned off by VIDCOMBINE_NO_OPENCV"
        else:
            tracker, problem = self._ask_tracker(job, sys.executable or "python3")
            if tracker is None and "opencv" in speech_installed():
                tracker, why = self._ask_tracker(job, speech_python())
                if tracker is not None:
                    python = speech_python()
                else:
                    problem = "the downloaded one doesn't work: {}".format(why)
        _tracker_python[:] = [python] if python else []
        self.tracker, self.tracker_problem, self.tracker_checked = tracker, problem, True

    @staticmethod
    def _ask_tracker(job, python):
        """ (tracker, None) or (None, why not) of OpenCV in that Python """
        try:
            out, _ = job.run([python, SCRIPT_PATH, "--tracker-info"], timeout=60)
            text = out.decode("utf-8", "replace").strip()
            if text.startswith("ok "):
                return text[3:], None
            return None, text[3:] if text.startswith("no ") else text or "it didn't say"
        except Cancelled:
            raise
        except Exception as e:  # (UserError, or anything else: it is only needed to follow an object)
            return None, str(e)

    def can_download_opencv(self):
        """ is OpenCV missing, so that downloading it (into the tools' environment) would help? """
        return self.tracker_checked and self.tracker is None and not os.environ.get("VIDCOMBINE_NO_OPENCV")

    def hw_encoders(self):
        """ the hardware encoders this ffmpeg was built with (whether the computer has the hardware is
        another matter: test_encoder) """
        return [e for e, (name, family, vendor) in VIDEO_CODECS.items() if vendor and e in self.encoders]

    def test_encoder(self, enc, job):
        """ encode a few frames with a hardware encoder, as an output would be (encoder_args): None when
        it works, else why not. ffmpeg lists every encoder it was built with, whether or not the computer
        has the graphics card (and driver) it needs, so only trying tells. """
        if enc.endswith("_vaapi") and not vaapi_device():
            return "no VA-API device (/dev/dri/renderD*)"
        s = RenderSettings(320, 240, Fraction(30))
        vf = ",".join(filter(None, ["format=yuv420p", hw_upload_filter(enc)]))
        cmd = ([self.ffmpeg, "-nostdin", "-hide_banner", "-loglevel", "error"] + encoder_device_args(enc)
               + ["-f", "lavfi", "-i", "testsrc2=size=320x240:rate=30", "-frames:v", "15", "-vf", vf]
               + encoder_args(enc, s) + ["-f", "null", "-"])
        try:
            job.run(cmd, timeout=30, background=True)
        except UserError as e:
            return hw_failure(e.details or str(e))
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
                out, _ = job.run([self.ffmpeg, "-hide_banner", "-h", "muxer=matroska"], timeout=20)
                self.mkv_default_mode = b"default_mode" in out
                for enc in set(HDR_ENCODERS) & self.encoders:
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
                 "H.265 encoder: " + ("libx265" if "libx265" in self.encoders else "none"),
                 "hardware encoders: " + (", ".join("{} ({})".format(e, "works" if self.hw.get(e) is True else
                                                                    "untested" if e not in self.hw else
                                                                    "not available: " + self.hw[e])
                                                    for e in self.hw_encoders()) or "none in this ffmpeg"),
                 "stabilization: " + stab.get(self.stab_method, "not available"),
                 "following an object: " + (self.tracker or "not available ({})".format(self.tracker_problem)),
                 "HDR to SDR: " + ("lut3d" if self.can_tonemap else "not available (no lut3d filter)"),
                 "keeping HDR: " + ("{} ({})".format(ENCODER_NAMES[self.hdr_encoder()], self.hdr_encoder())
                                    if self.hdr_encoder() else "not available (no 10-bit encoder)")]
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
HDR_ENCODERS = ("libx265", "libx264")
ENCODER_NAMES = {"libx265": "HEVC", "libx264": "H.264"}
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


def hdr_plan(caps, colors, keep):
    """ (out, note): what happens to HDR in an output made from clips with these colours (color_info).
    HDR is kept only when every clip is HDR of the same kind, so all of them look right side by side;
    then `out` is the output's colour, with the encoder to keep it. Otherwise `out` is None: the output is
    SDR and the HDR clips are converted. The note says which and why, for showing it. """
    hdr = [c for c in colors if c.get('hdr')]
    if not hdr:
        return None, ""
    kinds = {hdr_kind(c) for c in hdr}
    names = " and ".join(sorted({c['hdr'] for c in hdr}))
    enc = caps.hdr_encoder()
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
        why = "HDR ({}) is made SDR: this ffmpeg has no 10-bit encoder".format(names)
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
    if enc == "libx265":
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
        'acodec': audio.get('codec_name', '') if audio else '',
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
    # and the speech tools' transcripts, subtitles and choices beside their models (only those stay now)
    for name in ("subtitles", "transcripts"):
        shutil.rmtree(speech_dir(name), ignore_errors=True)
    try:
        os.remove(speech_dir("speech.json"))
    except OSError:
        pass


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
    'smoothing': 170,     # frames before and after used to smooth the camera path (at 30 fps: see
                          # default_smoothing)
    'zoom_mode': 'none',  # none; auto: zoom just enough to hide edges; adaptive
    'zoom': 0,            # extra zoom in percent
    'edges': 'black',     # black; keep: fill with the previous frame
    # what the frames are moved for: 'steady' the camera (vid.stab's analysis of its motion), or 'follow'
    # an object, keeping it in the middle of the crop (follow_path; the object is tracked with OpenCV)
    'mode': 'steady',
    'track': (),             # the object, marked by hand: ((time of the frame, x, y, w, h), …) in fractions
                             # of the frame as recorded (before turning), by time (see track_spec)
    'follow_smoothing': 15,  # frames before and after used to smooth the followed path (at 30 fps)
    'follow_hold': 0,        # % of the crop: the picture holds still while the object stays this near its middle
    'follow_zoom': 'adaptive',  # adaptive: zoom in as much as hiding the edges needs; inside: zoom only as
                                # `zoom` says, and stop following at the frame's edges; none: show the edges
}
MAX_SMOOTHING = 10000  # the most the Smoothing box takes: more than any frame rate's default (960 fps: 5440)
MAX_HOLD = 45  # the most the "Hold still within" box takes (%)


def default_smoothing(fps, at30=None):
    """ a new clip's smoothing: DEFAULT_STAB's (or at30) at 30 fps, and as many seconds at another frame rate. It counts
    frames, so the picture's size doesn't come into it. 170 smooths as much as OpenShot's window of 100: its
    window averages ±N frames evenly, where vid.stab's gaussian over ±N has most of its weight within ±N/3, so
    the two let through camera swings of the same speed (half power at about 15 s at 30 fps) at vid.stab ≈ 1.7
    × OpenShot. """
    at30 = DEFAULT_STAB['smoothing'] if at30 is None else at30
    return max(1, min(MAX_SMOOTHING, int(round(at30 * float(fps or 30) / 30))))


class ClipEvent(enum.Enum):
    """ what a clip tells its listeners (Clip.listen) has changed """
    PROBE = "probe"  # the file was read: its streams, length… are known, or it can't be used
    EDIT = "edit"    # an edit: crop, trim, turn, mute, stabilization settings…
    STAB = "stab"    # the stabilization analysis: started, progressed, done or failed
    PROXY = "proxy"  # the stabilized preview: the same
    STRIP = "strip"  # a filmstrip frame came
    THUMB = "thumb"  # a thumbnail came (or couldn't be made)
    SPEECH = "speech"  # the speech tools' work for it: started, progressed, done or failed


SPLIT_MIN = 0.05  # the shortest part a split leaves (as short as a trim may make a clip)


@dataclasses.dataclass(frozen=True)
class FileInfo:
    """ what reading the file found (parse_probe): it never changes, so copies of a clip share it, and
    background threads may read it at any time """
    width: int = 0
    height: int = 0
    sar: Fraction = Fraction(1)
    rotation: int = 0
    fps: Fraction = None
    duration: float = 0.0
    start: float = 0.0  # ffmpeg's times are counted from here
    is_image: bool = False
    video_index: int = None
    audio_index: int = None
    vcodec: str = ""
    acodec: str = ""  # (the sound's codec, "" when there is none)
    color: dict = dataclasses.field(default_factory=dict)  # color_info: whether it is HDR, its colour space


@dataclasses.dataclass
class Edits:
    """ what the user did to a clip: a copy of the clip (see Clip.duplicate) gets a copy of these """
    crop: tuple = None  # (x, y, w, h) in pixels of the upright frame
    trim_in: float = 0.0
    trim_out: float = None
    image_duration: float = 3.0
    muted: bool = False
    rotate: float = 0  # degrees clockwise, any angle in [0, 360)
    hflip: bool = False  # then mirrored left-right (any other mix of turns and mirrors comes to this)
    mirror_v: bool = False  # only for showing it: the mirror is shown as top-bottom (see view_turn)
    stab: dict = dataclasses.field(default_factory=lambda: dict(DEFAULT_STAB))
    # subtitle files for the video, timed from its start: ((path of a .srt file, language: an ISO 639-2 code
    # from LANGUAGES or "und", the track's name or "" for the language's, whether its track is shown by default),
    # …); each language is a subtitle track of the output (subtitle_tracks). At most one is the default. Tuples,
    # so a copy can share them.
    subtitles: tuple = ()

    def copy(self):
        return dataclasses.replace(self, stab=dict(self.stab))  # (the crop is a tuple: it is never changed)


class Clip:
    """ a video or picture in the list: its file (path, info: FileInfo), its edits (Edits), and the work and
    pictures made for it. The fields of info and edits read as the clip's own (clip.width, clip.trim_in…);
    those of edits can be set the same way. Every attribute is declared here (__slots__): a misspelt one
    fails at once instead of quietly being a new one. """
    __slots__ = ("id", "path", "name", "state", "error", "removed", "info", "edits", "_listeners",
                 "stab_state", "stab_progress", "stab_error", "stab_job",
                 "proxy", "proxy_state", "proxy_progress", "proxy_job",
                 "play_fallback", "play_failures", "play_ok",
                 "thumb", "thumb_orient", "thumb_span", "list_thumb", "list_thumb_for", "thumb_failed",
                 "edit_position", "strip", "strip_requested", "strip_jobs",
                 "speech_job", "speech_state", "speech_progress", "speech_text", "speech_error")
    _ids = itertools.count(1)

    def __init__(self, path):
        self.id = next(Clip._ids)
        # absolute, so a name like "-x.mp4" or "concat:x" can't be taken for an option or a protocol
        self.path = os.path.abspath(path)
        self.name = os.path.basename(self.path)
        self.state = 'probing'  # probing | ok | error
        self.error = None
        self.removed = False
        self.info = FileInfo()  # until the file is read
        self.edits = Edits()
        self._listeners = []
        # background work: the stabilization analysis and preview are of the kept part
        self.stab_state = 'off'  # off | analyzing | ready | error
        self.stab_progress = 0.0
        self.stab_error = None
        self.stab_job = None
        self.proxy = None  # the stabilized preview: {key, path, width, height, start}
        self.proxy_state = 'none'  # none | rendering | ready | error
        self.proxy_progress = 0.0
        self.proxy_job = None
        # when GTK can't play the video's picture (no decoder for it, or too slow: only the sound would
        # play), the editor plays the frames ffmpeg decodes instead
        self.play_fallback = None  # GStreamer can't play its picture in real time: None, or why:
                                   # "no decoder" | "too slow" | "error" (the last two only once they
                                   # have happened PLAY_TRIES times: until then each play tries again)
        self.play_failures = 0
        self.play_ok = False       # GStreamer has shown it plays its picture in real time
        # pictures
        self.thumb = None  # the whole (turned) frame; the editor draws the crop on top of it
        self.thumb_orient = (0, False)
        self.thumb_span = None  # (start, end or None) of the part of the video the thumbnail's frame is from
        self.list_thumb = None  # what the list shows: cropped like the clip, from its kept part
        self.list_thumb_for = None  # the (crop, time) list_thumb was made for
        self.thumb_failed = False
        self.edit_position = None  # where the editor panel was, to return there
        self.strip = {}  # filmstrip: key (its time in ms, exact) -> (time, texture, exact: the frame at that
                         # time, not the keyframe near it)
        self.strip_requested = set()  # the keys asked for (made, or on their way)
        self.strip_jobs = {}  # key -> the Job making it, while it is on its way
        # the speech tools making subtitles for it (App.start_speech)
        self.speech_job = None
        self.speech_state = 'off'  # off | working | error
        self.speech_progress = 0.0
        self.speech_text = ""  # what they are doing
        self.speech_error = None  # (a UserError)

    def apply_probe(self, info):
        self.info = FileInfo(**info)
        self.state = 'ok'
        if self.stab['smoothing'] == DEFAULT_STAB['smoothing'] and not self.is_image:
            self.stab['smoothing'] = default_smoothing(self.fps)  # (not one chosen already)
        if self.stab['follow_smoothing'] == DEFAULT_STAB['follow_smoothing'] and not self.is_image:
            self.stab['follow_smoothing'] = default_smoothing(self.fps, DEFAULT_STAB['follow_smoothing'])

    def duplicate(self):
        """ another clip of the same file: the same file info (it is shared) and a copy of the edits.
        What is known about how it plays and the pictures already made are taken over too (they don't
        change); everything else (background work, listeners) is its own, as new. """
        c = Clip(self.path)
        c.state, c.error = self.state, self.error
        c.info = self.info
        c.edits = self.edits.copy()
        c.play_fallback, c.play_failures, c.play_ok = self.play_fallback, self.play_failures, self.play_ok
        c.thumb, c.thumb_orient, c.thumb_failed = self.thumb, self.thumb_orient, self.thumb_failed
        c.thumb_span = self.thumb_span
        c.list_thumb, c.list_thumb_for = self.list_thumb, self.list_thumb_for
        c.strip = dict(self.strip)  # only those made: the ones on their way go to this clip
        c.strip_requested = set(c.strip)
        return c

    def thumb_fits(self):
        """ is the thumbnail a frame of the kept part, so the editor can show it until the frame at the playhead
        comes? (A piece split off a video starts with the whole video's, of some other scene.) """
        if self.thumb is None:
            return False
        if self.is_image or self.thumb_span is None:
            return True
        lo, hi = self.thumb_span
        return lo >= self.trim_in - 1e-6 and (self.trim_out is None or (hi is not None and hi <= self.trim_out + 1e-6))

    def drop_strip(self):
        """ forget the filmstrip, and stop making the frames on their way """
        for job in self.strip_jobs.values():
            job.cancel()
        self.strip, self.strip_requested, self.strip_jobs = {}, set(), {}

    def snapshot(self):
        """ a detached copy of the file info and edits, with the same properties (vw, orient, display_size…),
        for work in another thread: it doesn't change while the work runs, whatever the user does """
        c = object.__new__(Clip)
        c.id, c.path, c.name, c.state, c.error = self.id, self.path, self.name, self.state, self.error
        c.info, c.edits = self.info, self.edits.copy()
        return c

    def split_point(self, t):
        """ where splitting the kept part at about t would cut: the start of the frame shown at t (each part
        keeps at least SPLIT_MIN), or None when that is too near an end """
        if self.is_image or self.state != 'ok':
            return None
        fps = float(self.fps or 30)
        # on a frame, so the frame there begins the second part: the first one starting at or after t, as
        # the still at t is (an accurate seek to t gives that frame), give or take a rounding error
        t = math.ceil(t * fps - 1e-3) / fps
        end = self.trim_out if self.trim_out is not None else self.duration
        if t - self.trim_in < SPLIT_MIN - 1e-6 or end - t < SPLIT_MIN - 1e-6:
            return None
        return t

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
    def following(self):
        """ are its frames moved to follow an object (rather than to steady the camera)? """
        return self.stab_on and self.stab['mode'] == 'follow'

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
        if not isinstance(what, ClipEvent):  # a misspelt event would reach nobody, unnoticed
            raise TypeError("not a ClipEvent: {!r}".format(what))
        for fn in list(self._listeners):
            fn(self, what)


def _clip_fields():
    """ clip.width (and the other FileInfo fields) reads clip.info.width; clip.trim_in (and the other Edits
    fields) reads and sets clip.edits.trim_in """
    def read(part, name):
        return lambda self: getattr(getattr(self, part), name)

    def write(part, name):
        return lambda self, v: setattr(getattr(self, part), name, v)
    for f in dataclasses.fields(FileInfo):
        setattr(Clip, f.name, property(read("info", f.name)))
    for f in dataclasses.fields(Edits):
        setattr(Clip, f.name, property(read("edits", f.name), write("edits", f.name)))


_clip_fields()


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
    return {'kind': 'motion', 'path': clip.path, 'video_index': clip.video_index, 'shakiness': st['shakiness'],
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


STAB_PAD = 8  # black added around a frame before vidstabtransform moves it, so the empty edge is clean


def stab_filter(method, stab, moves=None):
    """ the filters that stabilize a clip. With vid.stab, `moves` is the file of each frame's move
    (write_stab_moves): the moves the stabilized view draws, which vidstabtransform makes as they are
    (relative=0 and smoothing=0: no smoothing or zoom of its own). Two things are worked around:
    - `copy` hands vidstabtransform a frame of its own each time. vid.stab before 2026-07 (all its
      releases) remembers the decoder's frame when it can't change a frame in place, and later copies a
      frame into it when it can: the decoder's next frames are made from the damaged one, which shows as
      smeared blocks that grow until the next keyframe. ffmpeg's filter avoids that only since 2026-11
      (master since 2026-04); a frame that is always writable makes every frame go the in-place way.
    - With black edges, vid.stab blurs the frame's edge pixels 10 px out into the black (fixed in its
      code): a black border added first (and cut off after) is what gets blurred, so the edge is crisp. """
    if method == "vidstab":
        move = ("vidstabtransform=input={}:relative=0:smoothing=0:optzoom=0:zoom=0:crop={}:interpol=bicubic"
                .format(ff_quote(moves), stab['edges']))
        if stab['edges'] == 'black':
            move = "pad=iw+{d}:ih+{d}:{p}:{p}:black,{m},crop=iw-{d}:ih-{d}:{p}:{p}".format(
                d=2 * STAB_PAD, p=STAB_PAD, m=move)
        return "copy," + move
    if method == "deshake":
        return "deshake=edge={}".format("blank" if stab['edges'] == 'black' else "mirror")
    return None


_motions = collections.OrderedDict()  # (motion data file, width, height) -> stab_motions()
_motions_lock = threading.Lock()


def stab_motions(caps, trf, w, h, job):
    """ the camera's motion from each frame to the next, [(x, y, angle, zoom)] (pixels, radians, %), as
    vidstabtransform works it out from the analysis (trf) of w x h frames: it writes them to the file
    global_motions.trf in the folder it runs in, when asked to (debug), before it sees a frame """
    key = (trf, w, h)
    with _motions_lock:
        if key in _motions:
            _motions.move_to_end(key)
            return _motions[key]
    folder = tempfile.mkdtemp(prefix="motions-", dir=session_dir("stab"))
    try:
        job.run([caps.ffmpeg, "-nostdin", "-hide_banner", "-loglevel", "error", "-f", "lavfi", "-i",
                 "color=size={}x{}:rate=30".format(w, h), "-vf",
                 "format=yuv420p,vidstabtransform=input={}:debug=1".format(ff_quote(trf)), "-frames:v", "1",
                 "-f", "null", "-"], background=True, cwd=folder)  # (no time limit: long clips take a while)
        motions = []
        try:
            with open(os.path.join(folder, "global_motions.trf")) as f:
                for line in f:
                    parts = line.split()
                    if len(parts) >= 5 and not line.startswith("#"):
                        motions.append(tuple(float(v) for v in parts[1:5]))
        except (OSError, ValueError) as e:
            raise UserError("This ffmpeg's vid.stab doesn't tell the camera's motion ({}).".format(e))
    finally:
        shutil.rmtree(folder, ignore_errors=True)
    with _motions_lock:
        _motions[key] = motions
        while len(_motions) > 8:
            _motions.popitem(last=False)
    return motions


def smooth_path(cols, mu):
    """ each of the columns (of the same length) smoothed as vid.stab smooths the camera path: a gaussian,
    weights exp(-(k / (mu / 2))²) for the frames k = -mu…mu around each, divided by the weights of the frames
    in the clip. Worked out exactly that way every h = mu / 16 frames and in between by cubic interpolation,
    so it takes as long whatever the smoothing (exactly, it would take mu times as long: minutes for an hour
    at 60 fps). The smoothed path is smooth enough that the interpolation is off by about 2e-4 of the
    camera's shake: around a hundredth of a pixel, under a tenth at the largest smoothing. (What it misses
    is the small kinks the window's cut-off edges make, so a closer h only gains as much as it costs.) """
    n = len(cols[0]) if cols else 0
    if not mu or not n:
        return [list(col) for col in cols]
    sig2 = (mu / 2.0) ** 2
    ker = [math.exp(-((k - mu) ** 2) / sig2) for k in range(2 * mu + 1)]

    def at(i):  # exact, at frame i; also a little past either end (the window then reaches fewer frames)
        lo, hi = max(0, i - mu), min(n, i + mu + 1)
        kk = ker[lo - i + mu:hi - i + mu]
        ws = sum(kk)
        return [sum(map(float.__mul__, kk, col[lo:hi])) / ws for col in cols]
    h = mu // 16
    if h <= 1:
        return [list(c) for c in zip(*[at(i) for i in range(n)])]
    # nodes at -h, 0, h, 2h, … far enough past the end for every frame to have two on each side
    last = (n - 1) // h + 2
    nodes = [at(j * h) for j in range(-1, last + 1)]  # nodes[j + 1] is at j * h
    weights = []  # the cubic's weights of the four nodes about frame j * h + r, for each r
    for r in range(h):
        t = r / h
        weights.append((-t * (t - 1) * (t - 2) / 6, (t + 1) * (t - 1) * (t - 2) / 2,
                        -(t + 1) * t * (t - 2) / 2, (t + 1) * t * (t - 1) / 6))
    out = []
    for c in range(len(cols)):
        ys = [node[c] for node in nodes]
        col = []
        for j in range((n - 1) // h + 1):
            y0, y1, y2, y3 = ys[j:j + 4]
            col.extend(a * y0 + b * y1 + d * y2 + e * y3 for a, b, d, e in weights)
        out.append(col[:n])
    return out


def stab_path(motions, stab, w, h, zoom_speed=0.25):
    """ how vidstabtransform moves each frame, [(x, y, angle, zoom)], from the camera's motions: the path they
    add up to, less that path smoothed (a gaussian over `smoothing` frames each side), then zoomed as
    zoom_mode and zoom say. The smoothing and the auto zoom are vid.stab's own (relative motions, the gaussian
    path, no limits on the shift or angle); the adaptive zoom is worked out from where the frame's corners go.
    The stabilized view draws these moves and the saved video is made with them (stab_filter), so the two
    agree. """
    n = len(motions)
    if not n:
        return []
    # the camera's path. Not its zoom: vid.stab measures it, but ffmpeg's filter drops it (smoothZoom=0)
    cols = [list(itertools.accumulate(m[i] for m in motions)) for i in range(3)]
    smooth = smooth_path(cols, max(0, int(stab['smoothing'])))
    ts = [[a - b for a, b in zip(col, sm)] for col, sm in zip(cols, smooth)]
    ts = [list(t) + [0.0] for t in zip(*ts)]
    extra = float(stab['zoom'])
    if stab['zoom_mode'] == 'auto' and n > 1:  # one zoom for the whole clip, enough for all but 1 % of frames
        cut = int(n * 0.01)
        xs, ys = sorted(t[0] for t in ts), sorted(t[1] for t in ts)
        extra += 100 * max(2 * max(xs[n - cut - 1], abs(xs[cut])) / w, 2 * max(ys[n - cut - 1], abs(ys[cut])) / h)
        extra = max(-60.0, min(60.0, extra))  # as vid.stab limits it
    elif stab['zoom_mode'] == 'adaptive' and n > 1:  # each frame's, changing by zoom_speed % a frame at most
        zooms = [stab_required_zoom(t, w, h) for t in ts]
        for i in range(n - 1):
            zooms[i + 1] = max(zooms[i + 1], zooms[i] - zoom_speed)
        for i in range(n - 1, 0, -1):
            zooms[i - 1] = max(zooms[i - 1], zooms[i] - zoom_speed)
        for t, z in zip(ts, zooms):
            t[3] = max(t[3], z)
    for t in ts:
        t[3] = min(90.0, t[3] + extra)  # (at 100 % the picture would shrink to nothing)
    return [tuple(t) for t in ts]


def stab_required_zoom(t, w, h):
    """ the zoom (%) that leaves no empty edge in a w x h frame moved by t (x, y, angle, zoom) """
    x, y, a = t[0], t[1], t[2]
    cx, cy = w / 2.0, h / 2.0
    ca, sa = math.cos(-a), math.sin(-a)
    zm = float("inf")
    for dx, dy in ((-cx, -cy), (cx, -cy), (-cx, cy), (cx, cy)):  # each corner, as taken from the frame
        for v, o, size in ((ca * dx + sa * dy, cx - x, w), (-sa * dx + ca * dy, cy - y, h)):
            if v > 1e-9:
                zm = min(zm, (size - o) / v)
            elif v < -1e-9:
                zm = min(zm, -o / v)
    return 100.0 * (1.0 - zm)


def stab_moves_spec(clip, analysis, first=0):
    """ the file of each frame's move that stabilizing the clip with vid.stab takes (stab_filter); the
    moves follow from the analysis and the smoothing and zoom, and are made by write_stab_moves. With
    `first`, the clip is a piece of the analysed one starting at its frame `first`: it gets those frames'
    moves, from the camera path of the whole. A clip that follows an object (analysis: its track_spec) is
    moved by follow_path, which also goes by the crop and turn. """
    st = clip.stab
    if analysis.get('kind') == 'track':
        keep = {k: st[k] for k in FOLLOW_SETTINGS}
        geo = follow_geometry(clip)
        key = hashlib.sha1("f1|{}|{}|{}|{}".format(analysis['key'], sorted(keep.items()), sorted(geo.items()),
                                                   first).encode()).hexdigest()
        return {'kind': 'track', 'trf': analysis['trf'], 'stab': keep, 'geo': geo, 'first': first,
                'file': os.path.join(session_dir("stab"), key + ".moves")}
    keep = {k: st[k] for k in ('smoothing', 'zoom_mode', 'zoom')}
    key = hashlib.sha1("m2|{}|{}|{}|{}|{}|{}|{}".format(analysis['key'], keep['smoothing'], keep['zoom_mode'],
                                                        keep['zoom'], clip.width, clip.height, first)
                       .encode()).hexdigest()
    return {'kind': 'motion', 'trf': analysis['trf'], 'stab': keep, 'width': clip.width, 'height': clip.height,
            'first': first, 'file': os.path.join(session_dir("stab"), key + ".moves")}


def write_stab_moves(caps, spec, job):
    """ write the moves (after the analysis): stab_path's (or follow_path's), in vid.stab's plain transforms
    format (frame, x, y, angle, zoom, extra), which vidstabtransform reads when the file isn't an analysis """
    if os.path.exists(spec['file']):
        return spec['file']
    if spec.get('kind') == 'track':
        moves = follow_path(read_track(spec['trf']), spec['stab'], spec['geo'])[spec.get('first', 0):]
        # (the track may end a frame or two before the video does, by how the frames' times are rounded:
        # the last move goes on)
        moves = moves + moves[-1:] * TRACK_PAD
    else:
        w, h = spec['width'], spec['height']
        moves = stab_path(stab_motions(caps, spec['trf'], w, h, job), spec['stab'], w, h)[spec.get('first', 0):]
    moves = moves or [(0.0, 0.0, 0.0, 0.0)]
    tmp = "{}.{}.tmp".format(spec['file'], os.getpid())
    try:
        with open(tmp, "w") as f:
            f.write("# each frame's move: frame x y angle zoom extra\n")
            for i, (x, y, a, z) in enumerate(moves):
                f.write("{} {:.6f} {:.6f} {:.9f} {:.6f} 0\n".format(i, x, y, a, z))
        os.replace(tmp, spec['file'])
    finally:
        if os.path.exists(tmp):
            os.remove(tmp)
    return spec['file']


# ---------------------------------------------------------------- following an object

SCRIPT_PATH = os.path.abspath(__file__)
TRACK_SIDE = 480    # the longer side (in square pixels) of the frames the tracker looks at
TRACK_CHUNK = 90    # frames decoded at a time to track backwards (they are held in memory)
TRACK_PAD = 120     # moves added after a track's last frame (see write_stab_moves)
TRACKERS = ("CSRT", "KCF", "MIL")  # OpenCV's trackers, the best first
FOLLOW_SETTINGS = ('follow_smoothing', 'follow_hold', 'follow_zoom', 'zoom')  # what follow_path goes by
FOLLOW_ZOOM_SPEED = 0.25  # %: the most the adaptive zoom changes from one frame to the next


_tracker_python = []  # [the Python with OpenCV] when it isn't this one: the tools' environment (Caps.check_tracker)


def track_worker_cmd(option):
    """ this script, run as a process of its own to track an object (track_worker). OpenCV is loaded only
    there: it brings GUI libraries of its own (Qt, or GTK 3), which mustn't meet GTK 4 in the window's
    process; and the window stays responsive while it tracks. """
    return [(_tracker_python[0] if _tracker_python else sys.executable) or "python3", SCRIPT_PATH, option]


def frame_to_view(x, y, rotate, hflip):
    """ a point of the frame as recorded (square pixels, from its middle) -> where it is once the frame is
    turned by `rotate` degrees clockwise and then mirrored (the same units, from the middle) """
    r = math.radians(rotate)
    vx, vy = x * math.cos(r) - y * math.sin(r), x * math.sin(r) + y * math.cos(r)
    return (-vx if hflip else vx), vy


def view_to_frame(vx, vy, rotate, hflip):
    """ the other way from frame_to_view """
    if hflip:
        vx = -vx
    r = math.radians(rotate)
    return vx * math.cos(r) + vy * math.sin(r), -vx * math.sin(r) + vy * math.cos(r)


def follow_geometry(clip):
    """ what follow_path needs to know of the clip's picture: its frame, how it is turned, and the crop """
    crop = clip.effective_crop
    return {'width': clip.width, 'height': clip.height, 'sar': float(clip.sar), 'rotate': clip.rotate,
            'hflip': clip.hflip, 'view': (clip.vw, clip.vh), 'crop': tuple(crop) if crop else None}


def _shown_scale(geo):
    """ (W, H, sw, sh, vw, vh): the frame as recorded in square pixels; the picture as shown (turned), in the
    same units and in its own pixels (those the crop is measured in) """
    W, H = geo['width'] * geo['sar'], geo['height']
    sw, sh = rotated_size(W, H, geo['rotate'])
    vw, vh = geo['view']
    return W, H, sw, sh, vw, vh


def shown_to_frame(px, py, geo):
    """ a point of the picture as shown (its pixels, from its top left) -> square pixels of the frame as
    recorded, from its middle """
    W, H, sw, sh, vw, vh = _shown_scale(geo)
    return view_to_frame((px / vw - 0.5) * sw, (py / vh - 0.5) * sh, geo['rotate'], geo['hflip'])


def frame_to_shown(x, y, geo):
    """ the other way from shown_to_frame """
    W, H, sw, sh, vw, vh = _shown_scale(geo)
    vx, vy = frame_to_view(x, y, geo['rotate'], geo['hflip'])
    return (vx / sw + 0.5) * vw, (vy / sh + 0.5) * vh


def box_to_shown(box, geo):
    """ a box in the frame as recorded ((x, y, w, h), fractions of it) -> the box around it in the picture as
    shown, (x0, y0, x1, y1) in its pixels """
    W, H = geo['width'] * geo['sar'], geo['height']
    x, y, w, h = box
    pts = [frame_to_shown((x + i * w - 0.5) * W, (y + j * h - 0.5) * H, geo) for i in (0, 1) for j in (0, 1)]
    return (min(p[0] for p in pts), min(p[1] for p in pts), max(p[0] for p in pts), max(p[1] for p in pts))


def shown_to_box(x0, y0, x1, y1, geo):
    """ a box drawn on the picture as shown (its pixels) -> the box around it in the frame as recorded,
    (x, y, w, h) in fractions of it, within it """
    W, H = geo['width'] * geo['sar'], geo['height']
    pts = [shown_to_frame(px, py, geo) for px in (x0, x1) for py in (y0, y1)]
    xs = [min(max(p[0] / W + 0.5, 0.0), 1.0) for p in pts]
    ys = [min(max(p[1] / H + 0.5, 0.0), 1.0) for p in pts]
    l, t = min(xs), min(ys)
    return (round(l, 5), round(t, 5), round(max(xs) - l, 5), round(max(ys) - t, 5))


def follow_window(geo):
    """ (the corners of what is kept of the picture, its middle), in square pixels of the frame as recorded
    from its middle. What is kept is the crop; without one, the whole frame. """
    W, H = geo['width'] * geo['sar'], geo['height']
    if not geo['crop']:
        return [(-W / 2, -H / 2), (W / 2, -H / 2), (-W / 2, H / 2), (W / 2, H / 2)], (0.0, 0.0)
    x, y, w, h = geo['crop']
    return ([shown_to_frame(px, py, geo) for px in (x, x + w) for py in (y, y + h)],
            shown_to_frame(x + w / 2, y + h / 2, geo))


def fill_gaps(values):
    """ a list with None where nothing is known, filled in: on a straight line between the values either
    side, and before the first (after the last) with it. None if nothing is known at all. """
    known = [i for i, v in enumerate(values) if v is not None]
    if not known:
        return None
    out = list(values)
    for i in range(known[0]):
        out[i] = values[known[0]]
    for i in range(known[-1] + 1, len(values)):
        out[i] = values[known[-1]]
    for a, b in zip(known, known[1:]):
        for i in range(a + 1, b):
            out[i] = values[a] + (values[b] - values[a]) * (i - a) / (b - a)
    return out


def follow_path(boxes, st, geo, zoom_speed=FOLLOW_ZOOM_SPEED):
    """ how vidstabtransform moves each frame to follow the object, [(x, y, angle, zoom)] as stab_path gives
    them, from its track: each frame's box (x, y, w, h: fractions of the frame as recorded), or None where it
    was lost (it is taken to have moved in a straight line meanwhile).

    The middle of the object is put in the middle of what is kept (the crop, follow_window). Its path is
    smoothed first: held still while the object stays within follow_hold % of the middle, then a gaussian
    over follow_smoothing frames each side, as smooth_path smooths the camera. vid.stab takes the picture at p
    (from the frame's middle) from z·p - t, where z = 1 - zoom / 100: so the object's middle c goes to the
    crop's middle m with t = z·m - c, and the crop then shows the frame from c + z·(corner - m). (vid.stab's
    middle is the middle pixel's: half a pixel right of and below the frame's, when its size is even.) follow_zoom
    says what keeps that inside the frame: 'adaptive' zooms in (smaller z) as far as it needs, changing by at
    most zoom_speed % a frame; 'inside' keeps the zoom and stops following at the frame's edges; 'none' does
    neither (the edges show). `zoom` (%) zooms in further in each. """
    n = len(boxes)
    if not n:
        return []
    sar = geo['sar']
    W, H = geo['width'] * sar, geo['height']
    cx = fill_gaps([None if b is None else (b[0] + b[2] / 2 - 0.5) * W for b in boxes])
    cy = fill_gaps([None if b is None else (b[1] + b[3] / 2 - 0.5) * H for b in boxes])
    if cx is None:
        return [(0.0, 0.0, 0.0, 0.0)] * n
    corners, (mx, my) = follow_window(geo)
    lo_x, hi_x = min(k[0] for k in corners) - mx, max(k[0] for k in corners) - mx
    lo_y, hi_y = min(k[1] for k in corners) - my, max(k[1] for k in corners) - my
    z0 = 1.0 - min(90.0, float(st['zoom'])) / 100.0
    hold = min(MAX_HOLD, max(0.0, float(st['follow_hold']))) / 100.0
    if hold > 0:  # the camera only moves once the object is that far from its middle
        dx, dy = hold * z0 * (hi_x - lo_x) / 2, hold * z0 * (hi_y - lo_y) / 2
        px, py = cx[0], cy[0]
        for i in range(n):
            px = min(max(px, cx[i] - dx), cx[i] + dx)
            py = min(max(py, cy[i] - dy), cy[i] + dy)
            cx[i], cy[i] = px, py
    cx, cy = smooth_path([cx, cy], max(0, int(st['follow_smoothing'])))
    zs = [z0] * n
    mode = st['follow_zoom']
    if mode == 'adaptive':
        def fit(px, py):  # the largest z that keeps the crop inside the frame
            z = z0
            for lo, hi, p, half in ((lo_x, hi_x, px, W / 2), (lo_y, hi_y, py, H / 2)):
                if hi > 1e-9:
                    z = min(z, (half - p) / hi)
                if lo < -1e-9:
                    z = min(z, (-half - p) / lo)
            return max(0.1, z)
        zooms = [100.0 * (1.0 - fit(cx[i], cy[i])) for i in range(n)]
        for i in range(n - 1):
            zooms[i + 1] = max(zooms[i + 1], zooms[i] - zoom_speed)
        for i in range(n - 1, 0, -1):
            zooms[i - 1] = max(zooms[i - 1], zooms[i] - zoom_speed)
        zs = [1.0 - z / 100.0 for z in zooms]
    elif mode == 'inside':
        for i in range(n):
            for col, lo, hi, half in ((cx, lo_x, hi_x, W / 2), (cy, lo_y, hi_y, H / 2)):
                a, b = -half - z0 * lo, half - z0 * hi
                col[i] = (a + b) / 2 if a > b else min(max(col[i], a), b)
    # (vid.stab's middle is e from the frame's: t = z·(m - e) - (c - e), in its own pixels)
    ex, ey = geo['width'] // 2 + 0.5 - geo['width'] / 2, geo['height'] // 2 + 0.5 - geo['height'] / 2
    moves = []
    for i in range(n):
        z = zs[i]
        moves.append(((z * mx - cx[i]) / sar + ex * (1 - z), z * my - cy[i] + ey * (1 - z), 0.0,
                      min(90.0, 100.0 * (1.0 - z))))
    return moves


def track_size(width, height, sar):
    """ the size the tracker sees the frames at: square pixels, TRACK_SIDE at most """
    w, h = width * float(sar), height
    s = min(1.0, TRACK_SIDE / max(w, h))
    return max(16, int(round(w * s / 2)) * 2), max(16, int(round(h * s / 2)) * 2)


def track_marks(clip):
    """ the clip's marks of the object, (time, x, y, w, h), in its kept part, by time """
    start, length = clip_range(clip)
    end = None if length is None else start + length
    return sorted(k for k in clip.stab['track'] if k[0] >= start - 1e-6 and (end is None or k[0] < end - 1e-6))


def track_spec(caps, clip):
    """ everything tracking the object a clip follows depends on (on the main thread), for run_track. It is
    tracked in pieces, each cached on its own, so marking it again only tracks it again from there to the next
    mark: forwards from each mark to the next one (or the end of the kept part), and backwards from the first
    one to the start. The frames are counted from the kept part's start, as stab_analysis_spec counts them. """
    if caps.tracker is None:
        raise UserError(caps.follow_problem() if caps.tracker_checked
                        else "Not known yet whether objects can be tracked.")
    start, length = clip_range(clip)
    end = None if length is None else start + length
    marks = track_marks(clip)
    if not marks:
        raise UserError("Mark the object to follow: drag a box around it on the picture.")
    tw, th = track_size(clip.width, clip.height, clip.sar)
    base = "track1|{}|{}|{}|{}x{}|{}".format(file_identity(clip.path), clip.video_index, caps.tracker, tw, th,
                                            clip.color.get('hdr'))
    folder = session_dir("track")
    segments = []

    def segment(kind, mark, until, note):
        key = hashlib.sha1("{}|{}|{:.6f}:{}|{}".format(base, kind, mark[0], ",".join("{:.5f}".format(v)
                                                                                    for v in mark[1:]), note)
                           .encode()).hexdigest()
        segments.append({'kind': kind, 't': mark[0], 'box': list(mark[1:]), 'until': until, 'key': key,
                         'out': os.path.join(folder, key + ".json")})
    if marks[0][0] > start + 1e-6:
        segment('back', marks[0], None, "from {}".format(secs(start)))
    for i, mark in enumerate(marks):
        until = marks[i + 1][0] if i + 1 < len(marks) else None
        segment('fwd', mark, until, "to {}".format(secs(until) if until is not None else
                                                  "end {}".format(secs(end) if end is not None else "")))
    key = hashlib.sha1("{}|{}|{}".format(base, secs(start), "|".join(s['key'] for s in segments))
                       .encode()).hexdigest()
    return {'kind': 'track', 'key': key, 'trf': os.path.join(folder, key + ".track"), 'path': clip.path,
            'video_index': clip.video_index, 'start': start, 'end': end, 'duration': clip.effective_duration,
            'fps': float(clip.fps or 30), 'table': frame_table(caps, clip.path, clip.video_index),
            'size': (tw, th), 'vf': frame_filter(caps, tw, th, color=clip.color), 'segments': segments}


def analysis_spec(caps, clip):
    """ what moving a clip's frames is worked out from: vid.stab's analysis of the camera's motion
    (stab_analysis_spec), or the track of the object it follows (track_spec) """
    return track_spec(caps, clip) if clip.stab['mode'] == 'follow' else stab_analysis_spec(clip)


def run_analysis(caps, spec, job, on_progress):
    """ make what analysis_spec says, unless it has been made already: its file, spec['trf'] """
    if spec.get('kind') == 'track':
        return run_track(caps, spec, job, on_progress)
    return run_stab_analysis(caps, spec, job, on_progress)


def write_json(path, data):
    tmp = "{}.{}.tmp".format(path, os.getpid())
    try:
        with open(tmp, "w") as f:
            json.dump(data, f, separators=(",", ":"))
        os.replace(tmp, path)
    finally:
        if os.path.exists(tmp):
            os.remove(tmp)


def read_track(path):
    """ a track run_track made: each frame's box (x, y, w, h), or None where the object was lost """
    with open(path) as f:
        return [tuple(b) if b else None for b in json.load(f)['boxes']]


def run_track(caps, spec, job, on_progress):
    """ track the object (spec: track_spec's) and write its track to spec['trf'] (read_track): each frame of
    the kept part's box. The pieces of it that haven't been tracked yet are tracked by a process of its own
    (track_worker), which writes each to its file; they are then put together. """
    with _analysis_locks_lock:
        lock = _analysis_locks.setdefault(spec['key'], threading.Lock())
    with lock:
        if os.path.exists(spec['trf']):
            on_progress(1.0)
            return spec['trf']
        table, fps = spec['table'], spec['fps']
        if table is None:
            try:
                table = read_frame_table(caps, spec['path'], spec['video_index'], job)
            except UserError as e:  # then the frames are counted by the frame rate
                log("couldn't read the frame times of {}: {}".format(os.path.basename(spec['path']), e))
        exact = table is not None and len(table) > 0

        def seek(k):  # where to seek to for frame k
            return table.seek_time(k) if exact and k < len(table) else max(0.0, (k - 0.5) / fps)
        first = frame_at(spec['start'], fps, table)
        last_t = spec['end'] if spec['end'] is not None else spec['start'] + spec['duration']
        jobs, total = [], 0
        for s in spec['segments']:
            if os.path.exists(s['out']):
                continue
            k = frame_at(s['t'], fps, table)
            if s['kind'] == 'back':
                chunks, e = [], k + 1  # the first one ends with the marked frame
                while e > first:
                    a = max(first, e - TRACK_CHUNK)
                    chunks.append({'seek': seek(a), 'count': e - a})
                    e = a
                if len(chunks) and k > first:
                    jobs.append({'box': s['box'], 'out': s['out'], 'mark': k, 'back': chunks})
                    total += k + 1 - first
                    continue
            else:
                count = None if s['until'] is None else frame_at(s['until'], fps, table) - k
                if count is None or count > 0:
                    jobs.append({'box': s['box'], 'out': s['out'], 'mark': k,
                                 'fwd': {'seek': seek(k), 'count': count,
                                         'end': spec['end'] if count is None else None}})
                    total += count if count is not None else max(1, int((last_t - s['t']) * fps))
                    continue
            write_json(s['out'], {'first': k, 'boxes': []})  # (nothing to track)
        if jobs:
            _run_track_worker(caps, {'ffmpeg': caps.ffmpeg, 'path': spec['path'], 'video_index': spec['video_index'],
                                     'vf': spec['vf'], 'size': spec['size'], 'jobs': jobs}, job, total, on_progress)
        boxes = []
        for s in spec['segments']:  # (the one before the first mark first, then the rest in order)
            with open(s['out']) as f:
                data = json.load(f)
            for i, b in enumerate(data['boxes']):
                at = data['first'] + i - first
                if at >= 0:
                    boxes.extend([None] * (at + 1 - len(boxes)))
                    boxes[at] = b
        write_json(spec['trf'], {'boxes': boxes})
        on_progress(1.0)
        return spec['trf']


def _run_track_worker(caps, payload, job, total, on_progress):
    """ run track_worker, telling it what to track (on its stdin) and passing on how far it is (from its
    "p <frames tracked>" lines). Why it failed is on an "e <why>" line: OpenCV may write to stderr too. """
    cmd = track_worker_cmd("--track-worker")
    p = job.popen(cmd, background=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                  stderr=subprocess.PIPE, universal_newlines=True, errors="replace", bufsize=1)
    err_lines = deque(maxlen=200)
    reader = threading.Thread(target=lambda: err_lines.extend(l.rstrip("\n") for l in p.stderr),
                              daemon=True, name="track-stderr")
    reader.start()
    try:
        try:
            p.stdin.write(json.dumps(payload))
            p.stdin.close()
        except (BrokenPipeError, OSError):
            pass  # (it ended at once: its stderr says why)
        why = None
        for line in p.stdout:
            if line.startswith("p "):
                try:
                    on_progress(min(0.99, int(line[2:]) / max(1, total)))
                except ValueError:
                    pass
            elif line.startswith("e "):
                why = line[2:].strip() or None
        p.wait()
    finally:
        _kill(p)
        p.wait()
        job._release(p)
    reader.join(5)
    job.check()
    if p.returncode != 0:
        err = "\n".join(err_lines)
        raise UserError(why or "The object couldn't be tracked.", err[-6000:] + "\n\n$ " + shlex.join(cmd))


def opencv_tracker():
    """ in the tracking process: (the cv2 module, a function making the best tracker it has, its name), or
    UserError saying why there is none """
    try:
        import cv2
    except Exception as e:  # (not installed, or it can't load its libraries)
        raise UserError("no OpenCV for Python: {}".format(e))
    for name in TRACKERS:
        for where in (cv2, getattr(cv2, "legacy", None)):
            make = getattr(where, "Tracker{}_create".format(name), None) if where is not None else None
            if make is None:
                continue
            try:
                make()
            except Exception:
                continue
            return cv2, make, name
    raise UserError("OpenCV {} has no object tracker ({})".format(cv2.__version__, ", ".join(TRACKERS)))


def tracker_info():
    """ --tracker-info: "ok <tracker> (OpenCV <version>)", or "no <why>" """
    try:
        cv2, make, name = opencv_tracker()
    except UserError as e:
        return "no " + str(e)
    return "ok {} (OpenCV {})".format(name, cv2.__version__)


def _track_frames(np, spec, seek, count=None, end=None):
    """ in the tracking process: the frames from the first at or after `seek` on (`count` of them, or up to
    the time `end`, or to the end), at the tracker's size, each as an array of BGR pixels """
    tw, th = spec['size']
    size = tw * th * 3
    cmd = [spec['ffmpeg'], "-nostdin", "-hide_banner", "-loglevel", "error"]
    if seek > 0:
        cmd += ["-ss", secs(seek)]
    if end is not None:
        cmd += ["-t", secs(max(0.001, end - max(seek, 0.0)))]  # (as seek_args, which saving uses, ends it)
    cmd += ["-i", spec['path'], "-map", "0:{}".format(spec['video_index']), "-vf", spec['vf']]
    if count is not None:
        cmd += ["-frames:v", str(count)]
    # every frame decoded, once: not made a constant frame rate (an ffmpeg before 5.1 has no -fps_mode)
    for sync in (["-fps_mode", "passthrough"], ["-vsync", "0"]):
        p = subprocess.Popen(cmd + sync + ["-f", "rawvideo", "-pix_fmt", "bgr24", "pipe:1"],
                             stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        err = []
        reader = threading.Thread(target=lambda: err.append(p.stderr.read()), daemon=True)
        reader.start()
        n = 0
        try:
            while True:
                data = p.stdout.read(size)
                if len(data) < size:
                    break
                n += 1
                yield np.frombuffer(data, np.uint8).reshape(th, tw, 3)
        finally:
            if p.poll() is None:
                p.kill()
            p.wait()
            reader.join(5)
        text = (err[0] if err else b"").decode("utf-8", "replace")
        if n == 0 and p.returncode and "fps_mode" in text:
            continue
        if n == 0 and p.returncode:
            raise UserError(ffmpeg_summary(text) or "ffmpeg couldn't read the video.", text)
        return


def _track_job(np, make, spec, job, progress):
    """ in the tracking process: one piece of a track (see run_track), as {first: the frame its first box is
    of, boxes: each frame's box, or None where the tracker lost the object} """
    tw, th = spec['size']

    def pixels(box):
        x, y, w, h = box
        w, h = min(max(4.0, w * tw), tw), min(max(4.0, h * th), th)
        x, y = min(max(0.0, x * tw), tw - w), min(max(0.0, y * th), th - h)
        return (int(round(x)), int(round(y)), max(4, int(round(w))), max(4, int(round(h))))

    def fraction(b):
        x, y, w, h = (float(v) for v in b)
        if w < 2 or h < 2 or x + w <= 0 or y + h <= 0 or x >= tw or y >= th:
            return None
        return [round(x / tw, 5), round(y / th, 5), round(w / tw, 5), round(h / th, 5)]
    tracker, boxes = None, []

    def track(frame):
        nonlocal tracker
        if tracker is None:  # the marked frame
            tracker = make()
            tracker.init(frame, pixels(job['box']))
            boxes.append([round(v, 5) for v in job['box']])
        else:
            ok, b = tracker.update(frame)
            boxes.append(fraction(b) if ok else None)
        progress()
    if 'fwd' in job:
        f = job['fwd']
        for frame in _track_frames(np, spec, f['seek'], f['count'], f['end']):
            track(frame)
        return {'first': job['mark'], 'boxes': boxes}
    for chunk in job['back']:  # the latest first, each gone through from its end
        frames = list(_track_frames(np, spec, chunk['seek'], chunk['count']))
        for frame in reversed(frames):
            track(frame)
        if not frames:
            break
    boxes.reverse()
    return {'first': job['mark'] - len(boxes) + 1, 'boxes': boxes}


def die_with_parent():
    """ (in a worker process) be killed when the app's process ends, even when it crashes or is killed, so no
    worker is left running on its own (holding the graphics card's memory, say). Linux only; elsewhere a worker
    stops when it next finds the app gone (its progress can't be told). """
    parent = os.getppid()
    try:
        import ctypes
        ctypes.CDLL(None).prctl(1, signal.SIGKILL)  # PR_SET_PDEATHSIG
    except Exception:
        return
    if os.getppid() != parent or parent == 1:  # (the app had already gone)
        os._exit(1)


def track_worker():
    """ --track-worker: the tracking process (run_track). Reads what to track as JSON on stdin, writes each
    piece's track to its file, and prints "p <frames tracked so far>" as it goes; failing, "e <why>", with
    the details on stderr """
    die_with_parent()

    def failed(why, details):
        try:
            print("e", " ".join(str(why).split()), flush=True)
        except (BrokenPipeError, OSError):
            pass
        sys.stderr.write("{}\n{}\n".format(why, details or ""))
    try:
        spec = json.load(sys.stdin)
        cv2, make, name = opencv_tracker()
        import numpy as np
        done = [0]

        def progress():
            done[0] += 1
            if done[0] % 5 == 0:
                print("p", done[0], flush=True)
        for job in spec['jobs']:
            write_json(job['out'], _track_job(np, make, spec, job, progress))
        print("p", done[0], flush=True)
        return 0
    except UserError as e:
        failed(e, e.details)
    except (BrokenPipeError, KeyboardInterrupt):
        pass
    except Exception as e:
        failed("The object couldn't be tracked: {}".format(e), traceback.format_exc())
    return 1


def proxy_size(clip, max_h=360):
    h = min(clip.height, max_h)
    h -= h % 2
    return round_up_even(h * clip.width * clip.sar / clip.height), h


def proxy_spec(caps, clip):
    """ the stabilized low-res preview of the kept part of a clip (the crop is drawn on top, not baked in),
    with deshake (vid.stab's is drawn as it plays: App._request_live) """
    method = caps.stab_method
    analysis = None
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
    # HDR is made SDR first: the stabilizers only work in 8 bits, too few for HDR without banding
    vf = ",".join(filter(None, ["setpts=PTS-STARTPTS", spec['sdr'], stab_filter(spec['method'], spec['stab']),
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

def frame_filter(caps, w, h, orient=(0, False), color=None, crop=None):
    """ ffmpeg filters that make a video's frames into the RGB pictures the editor shows: turned and
    mirrored, cropped, w x h, and SDR """
    vf = "scale={}:{}:flags=area".format(w, h)
    if needs_sdr(caps, color, None):
        vf += "," + sdr_filter(color, rgb=True)  # after the scale, so only the small picture is converted
    if crop:
        vf = "crop={2}:{3}:{0}:{1}:exact=1,".format(*crop) + vf
    if orient_filter(orient):
        vf = orient_filter(orient) + "," + vf
    return vf


def extract_rgb(caps, path, stream_index, t, w, h, job, accurate=True, background=False, crop=None,
                orient=(0, False), color=None, kept=None):
    """ one frame (turned and mirrored per `orient`, then cropped to (x, y, w, h)) as raw RGB bytes
    of exactly w x h pixels. An HDR frame (per `color`, the video's color_info) is made SDR, as it
    would look washed out shown as it is. `kept`: (start, end or None) of the clip's kept part, which a
    frame that needn't be accurate must still come from (a short piece of a split video may have no
    keyframe of its own: then it is the frame at t, decoded exactly). """
    vf = frame_filter(caps, w, h, orient, color, crop)
    seek = ["-ss", secs(t)] if t else []
    attempts = []  # (input options, a filter before the others)
    if not accurate:
        # any frame near t will do: decode only keyframes, which is several times faster (a 4K HEVC frame:
        # 0.1 s instead of 0.45 s). That gives the first keyframe from t on, or, when there is none after
        # t, the first one in the video; in a kept part, the first from t to its end, or none.
        nokey = ["-skip_frame", "nokey", "-threads", "1"]
        if kept is None:
            attempts += [(nokey + seek, None), (nokey, None)] if seek else [(nokey, None)]
        else:
            end = kept[1]
            # (a trim on the frames' times, from t: an input -t goes by the packets as they are read, so with
            # B-frames a keyframe shown a little after the end comes all the same; rawvideo ignores an output
            # one)
            attempts.append((nokey + seek, "trim=end={}".format(secs(end - (t or 0)))
                             if end is not None and end > (t or 0) else None))
    attempts.append((seek, None))
    if t:
        attempts.append((["-sseof", "-1"], None))  # past the last frame there is nothing; take one near the end
    for args, first in attempts:
        cmd = [caps.ffmpeg, "-nostdin", "-hide_banner", "-loglevel", "error"] + args
        cmd += ["-i", path, "-map", "0:{}".format(stream_index), "-frames:v", "1",
                "-vf", ",".join(filter(None, [first, vf])), "-f", "rawvideo", "-pix_fmt", "rgb24", "pipe:1"]
        try:
            out, _ = job.run(cmd, timeout=60, background=background)
        except UserError:
            if args is attempts[-1][0]:
                raise
            continue
        if len(out) == w * h * 3:
            return out
    raise UserError("Couldn't read a frame from {}.".format(os.path.basename(path)))


def extract_run(caps, path, stream_index, start, count, w, h, job, on_frame, orient=(0, False), color=None,
                fps_mode=True):
    """ `count` frames in a row, from the first one at or after `start` on (an accurate seek, as extract_rgb
    makes, so each is the picture extract_rgb gives for its time), made as extract_rgb makes them. Each is
    passed on as it is decoded: on_frame(time, rgb bytes) in this thread, time the frame's own (from the
    video's start). Returns how many came: fewer than count at the video's end. """
    vf = (frame_filter(caps, w, h, orient, color)
          + ",metadata=mode=add:key=vc.frame:value=1,metadata=mode=print:key=vc.frame")  # prints each one's time
    cmd = [caps.ffmpeg, "-nostdin", "-hide_banner", "-nostats", "-loglevel", "info"]
    cmd += (["-ss", secs(start)] if start > 0 else []) + ["-i", path, "-map", "0:{}".format(stream_index),
                                                          "-frames:v", str(count), "-vf", vf]
    # without this, raw output is padded with copies to a constant frame rate
    cmd += ["-fps_mode", "passthrough"] if fps_mode else ["-vsync", "0"]
    cmd += ["-f", "rawvideo", "-pix_fmt", "rgb24", "pipe:1"]
    p = job.popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    times, ended, tail, cv = [], [], deque(maxlen=40), threading.Condition()

    def read_times():
        try:
            for raw in p.stderr:
                line = raw.decode("utf-8", "replace")
                m = re.search(r"\] frame:\s*\d+\s+pts:\s*\S+\s+pts_time:\s*(-?[0-9.]+(?:e[-+]?\d+)?)", line)
                if m:
                    with cv:
                        times.append(round(float(m.group(1)) + max(start, 0.0), 6))  # (-ss: from there)
                        cv.notify()
                elif "vc.frame=" not in line:
                    tail.append(line.rstrip())
        finally:
            with cv:
                ended.append(True)
                cv.notify()
    reader = threading.Thread(target=read_times, daemon=True, name="frame-run-times")
    reader.start()
    n, size, eof = 0, w * h * 3, False
    try:
        while n < count:
            data = p.stdout.read(size)
            if len(data) < size:
                eof = True
                break
            with cv:  # its time is printed before it is written; wait for the line all the same
                cv.wait_for(lambda: len(times) > n or ended, timeout=10)
                t = times[n] if len(times) > n else None
            if t is None:
                break
            on_frame(t, data)
            n += 1
        if eof:
            p.wait()
    finally:
        _kill(p)
        p.wait()
        job._release(p)
    reader.join(5)
    job.check()
    if n < count and p.returncode:
        err = "\n".join(tail)
        if fps_mode and n == 0 and "fps_mode" in err:  # an ffmpeg older than 5.1
            return extract_run(caps, path, stream_index, start, count, w, h, job, on_frame, orient, color, False)
        raise UserError(ffmpeg_summary(err) or "Couldn't read frames from {}.".format(os.path.basename(path)),
                        err + "\n\n$ " + shlex.join(cmd))
    return n


class FrameTable:
    """ the times of a video's frames, exact: from the timestamps of its packets (read without decoding
    them), counted as ffmpeg's -ss counts them (from the file's start), in the order they are shown.
    Frames are numbered by where they are in it. """

    def __init__(self, times):
        self.times = times  # rising

    def __len__(self):
        return len(self.times)

    def at(self, t):
        """ the frame shown at t: the first one starting at or after t, as an accurate seek to t gives
        (len(self) past the last one) """
        return bisect.bisect_left(self.times, t - 1e-6)

    def seek_time(self, k):
        """ where to seek to for frame k: half way from the frame before, so however ffmpeg rounds the time,
        the first frame from there on is k """
        return 0.0 if k <= 0 else (self.times[k - 1] + self.times[k]) / 2

    def frame_of(self, t):
        """ the frame a time ffmpeg printed is of, give or take its rounding (None: none is that near) """
        times = self.times
        if not times:
            return None
        i = bisect.bisect_left(times, t)
        k = min((j for j in (i - 1, i) if 0 <= j < len(times)), key=lambda j: abs(times[j] - t))
        gaps = ([times[k] - times[k - 1]] if k > 0 else []) + ([times[k + 1] - times[k]] if k + 1 < len(times) else [])
        return k if abs(t - times[k]) < min(gaps or [1.0]) / 4 else None


def read_frame_table(caps, path, stream_index, job):
    """ the FrameTable of a video stream, or None when its packets have no timestamps to go by. ffprobe
    reads the packets without decoding them: quick, but it reads the whole file. """
    out, _ = job.run([caps.ffprobe, "-v", "error", "-select_streams", str(stream_index), "-show_entries",
                      "format=start_time:stream=time_base:packet=pts,flags", "-of", "compact", path],
                     timeout=900, background=True)
    tb, start, pts = None, 0.0, set()
    for line in out.decode("utf-8", "replace").splitlines():
        kind, _, rest = line.partition("|")
        fields = dict(f.partition("=")[::2] for f in rest.split("|"))
        try:
            if kind == "packet":
                # (D: a frame an edit list leaves out, which ffmpeg doesn't show)
                if fields.get('pts', 'N/A') != 'N/A' and 'D' not in fields.get('flags', ''):
                    pts.add(int(fields['pts']))
            elif kind == "stream":
                tb = Fraction(fields['time_base'])
            elif kind == "format" and fields.get('start_time', 'N/A') != 'N/A':
                start = float(fields['start_time'])
        except (ValueError, ZeroDivisionError):
            continue
    if not tb or len(pts) < 2:
        return None
    num, den = tb.numerator, tb.denominator
    times = [p * num / den - start for p in sorted(pts)]
    return FrameTable([t for t in times if t >= -1e-6])


_frame_tables = collections.OrderedDict()  # (file identity, stream) -> FrameTable, None (none to be had), or
#                                            while it is being read, the [on_ready] waiting for it. Main thread.
FRAME_TABLES_KEPT = 16


def frame_table(caps, path, stream_index, on_ready=None):
    """ the FrameTable of a video stream once it has been read, else None: it is read in the background (once
    per file), and on_ready(table) is called on the main thread when it has been """
    if not caps.ffprobe:
        return None
    key = (file_identity(path), stream_index)
    have = _frame_tables.get(key, ())
    if isinstance(have, list):
        if on_ready is not None and on_ready not in have:
            have.append(on_ready)
        return None
    if have != ():
        _frame_tables.move_to_end(key)
        return have
    _frame_tables[key] = [on_ready] if on_ready is not None else []

    def work():
        table = None
        try:
            table = read_frame_table(caps, path, stream_index, Job(name="frame times"))
        except (UserError, Cancelled) as e:
            log("couldn't read the frame times of {}: {}".format(os.path.basename(path), e))
        except Exception:
            report_exception(*sys.exc_info(), context="frame times")
        idle(_frame_table_read, key, table)
    threading.Thread(target=work, daemon=True, name="frame-times").start()
    return None


def _frame_table_read(key, table):
    waiting = _frame_tables.get(key)
    _frame_tables[key] = table
    _frame_tables.move_to_end(key)
    for old in [k for k, v in _frame_tables.items() if not isinstance(v, list)][:-FRAME_TABLES_KEPT]:
        del _frame_tables[old]
    for cb in waiting if isinstance(waiting, list) else []:
        cb(table)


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
    kept = None if clip.is_image else (clip.trim_in, clip.trim_out)  # (not frames of another piece of it)
    found = []
    for t in times:
        job.check()
        data = extract_rgb(caps, clip.path, clip.video_index, t, w, h, job, accurate=False, background=True,
                           orient=clip.orient, color=clip.color, kept=kept)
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

# the video codecs an output can be made with (Codec in the window): encoder -> (name, codec family, the
# hardware's maker or "" for a software encoder). A hardware encoder is offered once a test encode with it
# has worked (Caps.test_encoder). COPY_CODEC keeps the video as it is.
VIDEO_CODECS = {
    "libx264": ("H.264 (x264)", "h264", ""),
    "libx265": ("H.265 / HEVC (x265)", "hevc", ""),
    "h264_nvenc": ("H.264 (NVIDIA NVENC)", "h264", "NVIDIA"),
    "hevc_nvenc": ("H.265 (NVIDIA NVENC)", "hevc", "NVIDIA"),
    "h264_qsv": ("H.264 (Intel Quick Sync)", "h264", "Intel"),
    "hevc_qsv": ("H.265 (Intel Quick Sync)", "hevc", "Intel"),
    "h264_vaapi": ("H.264 (VA-API)", "h264", "VA-API"),
    "hevc_vaapi": ("H.265 (VA-API)", "hevc", "VA-API"),
    "h264_amf": ("H.264 (AMD AMF)", "h264", "AMD"),
    "hevc_amf": ("H.265 (AMD AMF)", "hevc", "AMD"),
    "h264_videotoolbox": ("H.264 (Apple VideoToolbox)", "h264", "Apple"),
    "hevc_videotoolbox": ("H.265 (Apple VideoToolbox)", "hevc", "Apple"),
}
DEFAULT_CODEC = "libx264"
COPY_CODEC = "copy"


class RenderSettings:
    """ how a video is made (always as .mkv: OUTPUT_EXTS) """
    def __init__(self, width, height, fps, mute_all=False, crf=20, preset="medium", codec=DEFAULT_CODEC):
        self.width, self.height, self.fps = width, height, fps
        self.mute_all, self.crf, self.preset = mute_all, crf, preset
        self.codec = codec  # a VIDEO_CODECS encoder, or COPY_CODEC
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


def audio_args():
    """ how the sound of a finished video is encoded """
    return ["-c:a", "aac", "-b:a", "160k"]


def video_encoder(caps, s):
    """ the encoder an output's video is made with: the HDR encoder when HDR is kept, else the codec chosen;
    H.264 is x264's, or what this ffmpeg has instead (h264_encoder) """
    if s.hdr:
        return s.hdr['encoder']
    if s.codec in VIDEO_CODECS and s.codec != "libx264":
        return s.codec
    return caps.h264_encoder


def encoder_args(enc, s):
    """ options for encoding with enc (one of VIDEO_CODECS) at about the quality x264 gives at CRF s.crf.
    Each has a scale of its own (CRF, CQ, QP); x265 and the hardware encoders take a few steps more for the
    same look. Apple's has no quality scale everywhere, so it gets a bit rate. """
    hevc = VIDEO_CODECS[enc][1] == "hevc"

    def q(h264, h265):
        return str(min(51, max(0, s.crf + (h265 if hevc else h264))))
    if enc == "libx264":
        return ["-c:v", enc, "-preset", s.preset, "-crf", str(s.crf)]
    if enc == "libx265":
        return ["-c:v", enc, "-preset", s.preset, "-crf", q(0, 4), "-x265-params", "log-level=error"]
    if enc.endswith("_nvenc"):
        return ["-c:v", enc, "-preset", "p5", "-rc", "vbr", "-cq", q(3, 5), "-b:v", "0"]
    if enc.endswith("_qsv"):
        return ["-c:v", enc, "-preset", "medium", "-global_quality", q(3, 5)]
    if enc.endswith("_vaapi"):
        return ["-c:v", enc, "-rc_mode", "CQP", "-qp", q(3, 5)]
    if enc.endswith("_amf"):
        return (["-c:v", enc, "-quality", "quality", "-rc", "cqp", "-qp_i", q(3, 5), "-qp_p", q(3, 5)]
                + ([] if hevc else ["-qp_b", q(3, 5)]))
    if enc.endswith("_videotoolbox"):
        bits_per_pixel = 0.15 * 2 ** ((20 - s.crf) / 6) * (0.6 if hevc else 1.0)
        return ["-c:v", enc, "-b:v", str(int(s.width * s.height * float(s.fps) * bits_per_pixel))]
    raise UserError("Unknown video encoder {}.".format(enc))


# what a hardware encoder's failure usually means, by a piece of ffmpeg's message
HW_FAILURES = (("libcuda", "no NVIDIA driver"), ("libnvidia-encode", "no NVIDIA encoding driver"),
               ("No capable devices", "no NVIDIA card that can encode this"),
               ("No NVENC capable", "no NVIDIA card that can encode this"),
               ("Driver does not support", "the NVIDIA driver is too old for this ffmpeg"),
               ("MFX session", "no Quick Sync graphics"),
               ("No VA display", "the VA-API driver didn't start"), ("vaapi_device", "the VA-API device didn't open"),
               ("No usable encoding profile", "the graphics card can't encode this"),
               ("amfrt", "no AMD AMF driver"), ("DLL", "no AMD AMF driver"),
               ("cannot create compression session", "no hardware encoder"))


def hw_failure(stderr):
    """ why a hardware encoder's test failed, in a few words, from ffmpeg's error output """
    lines = [re.sub(r"^\[[^]]*\]\s*", "", l.strip()) for l in stderr.splitlines() if l.strip()]
    lines = [l for l in lines if not l.startswith("$ ") and not re.match(
        r"(Error while (opening encoder|filtering)|Nothing was written|Error parsing|Conversion failed|"
        r"Error initializing output|Device creation failed)", l)]
    for l in lines:
        for key, why in HW_FAILURES:
            if key.lower() in l.lower():
                return "{} ({})".format(why, l.rstrip("."))
    return lines[0].rstrip(".") if lines else "the test encode failed"


def vaapi_device():
    """ the VA-API device (a graphics card's render node) to encode with, or None """
    dev = os.environ.get("VIDCOMBINE_VAAPI_DEVICE")
    if dev:
        return dev
    nodes = sorted(glob.glob("/dev/dri/renderD*"))
    return nodes[0] if nodes else None


def encoder_device_args(enc):
    """ ffmpeg options (before its input) that open the device a hardware encoder needs """
    if enc and enc.endswith("_vaapi"):
        return ["-vaapi_device", vaapi_device() or "/dev/dri/renderD128"]
    return []


def hw_upload_filter(enc):
    """ the filter that hands the frames to the graphics card, for an encoder that only takes them there """
    return "format=nv12,hwupload" if enc and enc.endswith("_vaapi") else None


def codec_args(caps, s):
    if s.hdr:
        return hdr_video_args(s), audio_args()
    enc = video_encoder(caps, s)
    if enc == "libopenh264":
        v = ["-c:v", "libopenh264", "-b:v", str(int(s.width * s.height * float(s.fps) * 0.12))]
    elif enc == "mpeg4":
        v = ["-c:v", "mpeg4", "-q:v", "3"]
    elif enc not in VIDEO_CODECS:
        raise UserError("This ffmpeg has no usable video encoder.", install_hint("ffmpeg"))
    elif enc not in caps.encoders:
        raise UserError("This ffmpeg has no {} encoder ({}). Choose another codec.".format(VIDEO_CODECS[enc][0], enc),
                        install_hint("ffmpeg"))
    else:
        v = encoder_args(enc, s)
    return v, audio_args()


def copy_problem(clips, keep_hdr=True):
    """ why the output can't be its video as it is, copied without re-encoding (None when it can). That
    takes a single video with nothing done to its picture (its sound can be muted, subtitles added). """
    ok = [c for c in clips if c.state == 'ok']
    if not ok:
        return "there is no video yet"
    if len(ok) > 1:
        return "joining {} clips needs re-encoding: only a single video can be kept as it is".format(len(ok))
    c = ok[0]
    if c.is_image:
        return "a picture is made into a video by encoding it"
    if c.trim_in > 1e-6 or c.trim_out is not None:
        return "the clip is trimmed, and cutting it on the exact frame needs re-encoding"
    if c.stab_on:
        return "the clip {}".format("follows an object" if c.following else "is steadied")
    if c.effective_crop:
        return "the clip is cropped"
    if orient_filter(c.orient):
        return "the clip is turned or mirrored"
    if c.hdr and not keep_hdr:
        return "the clip's HDR is made SDR (Keep HDR is off)"
    return None


def copy_command(caps, s, c, out, subs=()):
    """ save clip c's video and sound as they are (copy_problem says when it can be), with the subtitle
    tracks `subs` as join_command adds them """
    cmd = [caps.ffmpeg, "-nostdin", "-hide_banner", "-loglevel", "warning", "-y", "-progress", "pipe:1", "-nostats",
           "-i", c.path]
    for sub in subs:
        cmd += ["-f", "srt", "-i", sub[0]]
    cmd += ["-map", "0:{}".format(c.video_index), "-c:v", "copy"]
    if s.mute_all or c.muted or not c.has_audio:
        cmd.append("-an")
    else:
        cmd += ["-map", "0:{}".format(c.audio_index), "-c:a", "copy"]
    return cmd + subtitle_args(caps, subs) + [out]


PREVIEW_HEIGHT = 360


def output_frame(s, preview):
    W, H = s.width, s.height
    if preview and H > PREVIEW_HEIGHT:
        W, H = round_up_even(W * PREVIEW_HEIGHT / H), PREVIEW_HEIGHT
    return W, H


def part_spec(caps, c, s, parts_dir, preview=False, whole=None):
    """ how to encode one clip into its part of the output. Each clip is its own small ffmpeg job,
    so progress shows clip by clip and an unchanged clip's part can be reused next time. A preview is
    always SDR; otherwise HDR is kept as s.hdr says, or the clip is made SDR. `whole`: the clip that c is a
    piece of (the Split tab's Export Separate Clips), whose vid.stab analysis and camera path it shares, so
    it is stabilized just as the whole is shown (not smoothed and zoomed on its own); on the main thread. """
    W, H = output_frame(s, preview)
    hdr_out = None if preview else s.hdr
    sdr = sdr_filter(c.color) if needs_sdr(caps, c.color, hdr_out) else None
    fps = "{}/{}".format(s.fps.numerator, s.fps.denominator)
    method = caps.stab_method if c.stab_on else None
    if c.following and method != "vidstab":
        raise UserError("{} can't follow an object. {}".format(c.name, caps.follow_problem()))
    analysis = analysis_spec(caps, whole or c) if method == "vidstab" else None
    first = 0
    if analysis and whole is not None:  # the piece's first frame, counted in the whole's kept part
        table, fps = frame_table(caps, c.path, c.video_index), float(c.fps or 30)
        first = max(0, frame_at(c.trim_in, fps, table) - frame_at(whole.trim_in, fps, table))
    moves = stab_moves_spec(c, analysis, first) if analysis else None
    enc = None if preview else video_encoder(caps, s)
    cmd = [caps.ffmpeg, "-nostdin", "-hide_banner", "-loglevel", "warning", "-y", "-progress", "pipe:1", "-nostats"]
    cmd += encoder_device_args(enc)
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
            v.append(stab_filter(method, c.stab, moves and moves['file']))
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
    if hw_upload_filter(enc):
        v.append(hw_upload_filter(enc))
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
            'analysis': analysis, 'moves': moves}


def estimate_part_bytes(caps, c, s, preview=False):
    """ back-of-the-envelope size of one clip's part, on the generous side so a warning comes early """
    W, H = output_frame(s, preview)
    crf = 26 if preview else s.crf
    # x264 at CRF 20 typically gives 0.1-0.15 bits per pixel on camera footage (more if it is dim and grainy);
    # 0.25 leaves room for that. The size about doubles for every 6 steps lower.
    bits_per_pixel = 0.25 * 2 ** ((20 - crf) / 6)
    enc = None if preview else video_encoder(caps, s)
    if enc == "mpeg4":
        bits_per_pixel *= 2
    elif enc in VIDEO_CODECS:
        name, family, vendor = VIDEO_CODECS[enc]
        bits_per_pixel *= (1.6 if vendor else 1.0) * (0.6 if family == "hevc" else 1.0)
    video = W * H * float(s.fps) * c.effective_duration * bits_per_pixel / 8
    audio = 0 if s.mute_all else 48000 * 2 * 2 * c.effective_duration  # 16-bit stereo PCM until the join
    return video + audio


def join_command(caps, s, list_file, out, preview=False, subs=()):
    """ join the parts: the video is copied, only the sound is encoded (once, for the whole video). `subs`:
    the subtitle tracks, [(.srt file, language, name, whether it is the default)] (write_subtitle_track), each a
    track of its own """
    cmd = [caps.ffmpeg, "-nostdin", "-hide_banner", "-loglevel", "warning", "-y", "-progress", "pipe:1", "-nostats",
           "-f", "concat", "-safe", "0", "-i", list_file]
    for sub in subs:
        cmd += ["-f", "srt", "-i", sub[0]]
    cmd += ["-map", "0:v", "-c:v", "copy"]
    if s.mute_all:
        cmd.append("-an")
    else:
        aargs = ["-c:a", "aac", "-b:a", "128k"] if preview else audio_args()
        cmd += ["-map", "0:a"] + aargs + ["-af", "aresample=async=1"]
    cmd += subtitle_args(caps, subs)
    if preview:  # (an .mp4 in the session folder, which the preview window plays as it loads)
        cmd += ["-movflags", "+faststart"]
    return cmd + ["-map_metadata", "-1", "-map_chapters", "-1", out]


def subtitle_args(caps, subs):
    """ the options that make each of `subs` (the inputs after the first) a subtitle track of its own """
    if not subs:
        return []
    cmd = ["-c:s", subtitle_codec(caps)]
    for k, (path, lang, title, default) in enumerate(subs):
        cmd += ["-map", "{}:s".format(k + 1), "-metadata:s:s:{}".format(k), "language=" + language_tag(lang),
                "-metadata:s:s:{}".format(k), "title=" + title]
    # only the default track is shown until the viewer picks one: unmarked, ffmpeg would make the first of
    # several the default, and Matroska's muxer (before ffmpeg 5) the first of any. Its -default_mode is only
    # in ffmpeg 4.4 and later.
    for k, sub in enumerate(subs):
        cmd += ["-disposition:s:{}".format(k), "default" if sub[3] else "0"]
    if caps.mkv_default_mode:
        cmd += ["-default_mode", "infer_no_subs"]
    return cmd


def mkv_name(name):
    """ a file name for a saved video: videos are saved as .mkv, so another video type's ending is changed to
    .mkv, and .mkv is added to a name with none (or some other ending: "Trip.2024" is "Trip.2024.mkv") """
    stem, ext = os.path.splitext(name)
    if ext.lower() == ".mkv":
        return name
    return (stem if ext.lower() in MEDIA_EXTS else name) + ".mkv"


def write_concat_list(path, files):
    with open(path, "w", encoding="utf-8") as f:
        for name in files:
            f.write("file '{}'\n".format(name.replace("'", "'\\''")))


# ---------------------------------------------------------------- subtitles

# the languages a subtitle track can be marked with: (name, ISO 639-2/T code, its /B code where that differs,
# ISO 639-1 code). Matroska takes the /B code (language_tag).
LANGUAGES = (
    ("Afrikaans", "afr", "", "af"), ("Albanian", "sqi", "alb", "sq"), ("Amharic", "amh", "", "am"),
    ("Arabic", "ara", "", "ar"), ("Armenian", "hye", "arm", "hy"), ("Assamese", "asm", "", "as"),
    ("Azerbaijani", "aze", "", "az"), ("Bashkir", "bak", "", "ba"), ("Basque", "eus", "baq", "eu"),
    ("Belarusian", "bel", "", "be"), ("Bengali", "ben", "", "bn"), ("Bosnian", "bos", "", "bs"),
    ("Breton", "bre", "", "br"), ("Bulgarian", "bul", "", "bg"), ("Burmese", "mya", "bur", "my"),
    ("Catalan", "cat", "", "ca"), ("Chinese", "zho", "chi", "zh"), ("Croatian", "hrv", "", "hr"),
    ("Czech", "ces", "cze", "cs"), ("Danish", "dan", "", "da"), ("Dutch", "nld", "dut", "nl"),
    ("English", "eng", "", "en"), ("Estonian", "est", "", "et"), ("Faroese", "fao", "", "fo"),
    ("Filipino", "fil", "", ""), ("Finnish", "fin", "", "fi"), ("French", "fra", "fre", "fr"),
    ("Galician", "glg", "", "gl"), ("Georgian", "kat", "geo", "ka"), ("German", "deu", "ger", "de"),
    ("Greek", "ell", "gre", "el"), ("Gujarati", "guj", "", "gu"), ("Haitian Creole", "hat", "", "ht"),
    ("Hausa", "hau", "", "ha"), ("Hebrew", "heb", "", "he"), ("Hindi", "hin", "", "hi"),
    ("Hungarian", "hun", "", "hu"), ("Icelandic", "isl", "ice", "is"), ("Indonesian", "ind", "", "id"),
    ("Irish", "gle", "", "ga"), ("Italian", "ita", "", "it"), ("Japanese", "jpn", "", "ja"),
    ("Kannada", "kan", "", "kn"), ("Kazakh", "kaz", "", "kk"), ("Khmer", "khm", "", "km"),
    ("Korean", "kor", "", "ko"), ("Lao", "lao", "", "lo"), ("Latin", "lat", "", "la"), ("Latvian", "lav", "", "lv"),
    ("Lingala", "lin", "", "ln"), ("Lithuanian", "lit", "", "lt"), ("Luxembourgish", "ltz", "", "lb"),
    ("Macedonian", "mkd", "mac", "mk"), ("Malagasy", "mlg", "", "mg"), ("Malay", "msa", "may", "ms"),
    ("Malayalam", "mal", "", "ml"), ("Maltese", "mlt", "", "mt"), ("Maori", "mri", "mao", "mi"),
    ("Marathi", "mar", "", "mr"), ("Mongolian", "mon", "", "mn"), ("Nepali", "nep", "", "ne"),
    ("Norwegian", "nor", "", "no"), ("Occitan", "oci", "", "oc"), ("Pashto", "pus", "", "ps"),
    ("Persian", "fas", "per", "fa"), ("Polish", "pol", "", "pl"), ("Portuguese", "por", "", "pt"),
    ("Punjabi", "pan", "", "pa"), ("Romanian", "ron", "rum", "ro"), ("Russian", "rus", "", "ru"),
    ("Sanskrit", "san", "", "sa"), ("Serbian", "srp", "", "sr"), ("Shona", "sna", "", "sn"),
    ("Sindhi", "snd", "", "sd"), ("Sinhala", "sin", "", "si"), ("Slovak", "slk", "slo", "sk"),
    ("Slovenian", "slv", "", "sl"), ("Somali", "som", "", "so"), ("Spanish", "spa", "", "es"),
    ("Sundanese", "sun", "", "su"), ("Swahili", "swa", "", "sw"), ("Swedish", "swe", "", "sv"),
    ("Tajik", "tgk", "", "tg"), ("Tamil", "tam", "", "ta"), ("Tatar", "tat", "", "tt"), ("Telugu", "tel", "", "te"),
    ("Thai", "tha", "", "th"), ("Tibetan", "bod", "tib", "bo"), ("Turkish", "tur", "", "tr"),
    ("Turkmen", "tuk", "", "tk"), ("Ukrainian", "ukr", "", "uk"), ("Urdu", "urd", "", "ur"),
    ("Uzbek", "uzb", "", "uz"), ("Vietnamese", "vie", "", "vi"), ("Welsh", "cym", "wel", "cy"),
    ("Yiddish", "yid", "", "yi"), ("Yoruba", "yor", "", "yo"),
)
UNKNOWN_LANGUAGE = "und"  # ISO 639-2's "undetermined"
# what a file name may call a language: any of its codes or its name; and Norwegian's two written forms
# (but not the codes that are English words too, likely to end a video's name: "Trip to the sun.srt")
_NOT_LANGUAGE_NAMES = {"am", "as", "ba", "be", "bo", "ha", "la", "lo", "mi", "my", "ne", "so", "su", "arm", "bak",
                       "bur", "geo", "hat", "kan", "lat", "lin", "mac", "mal", "mar", "mon", "pan", "san", "sin",
                       "som", "sun", "tat"}
_LANGUAGE_NAMES = dict([(k, t) for name, t, b, two in LANGUAGES for k in (name.lower(), t, b, two)
                        if k and k not in _NOT_LANGUAGE_NAMES]
                       + [("nb", "nor"), ("nn", "nor"), ("nob", "nor"), ("nno", "nor")])
# words beside the language in a subtitle file's name that tell what kind of subtitles they are
_SUBTITLE_KIND_WORDS = {"sdh", "cc", "forced", "full", "default", "subs", "sub", "subtitles", "srt"}
SRT_MAX_BYTES = 20 * 2**20  # a subtitle file is small: a bigger one is surely some other file


def language_name(code):
    """ the English name of a language code (LANGUAGES), or the code itself """
    for name, t, b, two in LANGUAGES:
        if code in (t, b):
            return name
    return "Unknown language" if code == UNKNOWN_LANGUAGE else code


def language_tag(code):
    """ the code Matroska marks the language with: the ISO 639-2/B one """
    for name, t, b, two in LANGUAGES:
        if code == t:
            return b or t
    return code


def guess_language(path):
    """ the language a subtitle file's name says it is in, as video makers name them ("Film.en.srt",
    "Film_French.srt", "Film.pt-BR.sdh.srt", "Film - English.srt", "Film (French).srt", "Film [EN].srt"), or
    UNKNOWN_LANGUAGE. Only the last word (a code, or the language's English name) counts, after words like
    "SDH" or "forced", so a word in the video's own name isn't taken for one. """
    stem = os.path.splitext(os.path.basename(path))[0]
    words = [w.strip("-") for w in re.split(r"[._\s()\[\]{},]+", stem.lower())]
    words = [w for w in words if w][1:]  # (not the first: that is the video's name)
    for word in reversed(words[-3:]):
        if word in _SUBTITLE_KIND_WORDS or word.isdigit():  # (and a copy's number: "Film.en.2.srt")
            continue
        # (pt-br, zh-hans…; and Film-English)
        code = _LANGUAGE_NAMES.get(word) or _LANGUAGE_NAMES.get(word.split("-")[0]) \
            or _LANGUAGE_NAMES.get(word.split("-")[-1])
        return code or UNKNOWN_LANGUAGE
    if not words:  # a file named just "en.srt" or "English.srt", or "Film-English.srt"
        stem = stem.lower()
        return _LANGUAGE_NAMES.get(stem) or ("-" in stem and _LANGUAGE_NAMES.get(stem.rsplit("-", 1)[1])) \
            or UNKNOWN_LANGUAGE
    return UNKNOWN_LANGUAGE


def decode_text(data):
    """ a text file's bytes as text: UTF-8 or UTF-16 with a byte order mark, UTF-16 without one (told by
    its zero bytes: every other byte of plain text), UTF-8, or else Windows-1252, which most older subtitle
    files in Western languages are in """
    for bom, encoding in ((b"\xef\xbb\xbf", "utf-8-sig"), (b"\xff\xfe", "utf-16"), (b"\xfe\xff", "utf-16")):
        if data.startswith(bom):
            return data.decode(encoding, "replace")
    head = data[:4096]
    if len(head) >= 4 and head.count(0) * 3 > len(head):
        odd, even = head[1::2].count(0), head[0::2].count(0)
        return data.decode("utf-16-le" if odd > even else "utf-16-be", "replace")
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError:
        return data.decode("cp1252", "replace")


_SRT_STAMP = r"(\d+):(\d{1,2}):(\d{1,2})[,.](\d{1,3})"
_SRT_TIMING = re.compile(r"\s*{0}\s*-+>\s*{0}".format(_SRT_STAMP))


def _srt_secs(h, m, s, frac):
    return int(h) * 3600 + int(m) * 60 + int(s) + int(frac.ljust(3, "0")) / 1000


def parse_srt(text):
    """ the cues of a SubRip (.srt) file's text: [(start, end, text)] in seconds, by start. Forgiving, as
    players are: "." for ",", a missing blank line or cue number, extra spaces, a position after the times """
    lines = text.replace("\r\n", "\n").replace("\r", "\n").split("\n")
    cues, i = [], 0
    while i < len(lines):
        m = _SRT_TIMING.match(lines[i])
        i += 1
        if not m:
            continue
        g = m.groups()
        start, end = _srt_secs(*g[:4]), _srt_secs(*g[4:])
        body = []
        while i < len(lines) and lines[i].strip() and not _SRT_TIMING.match(lines[i]):
            body.append(lines[i].rstrip())
            i += 1
        if body and i < len(lines) and _SRT_TIMING.match(lines[i]) and body[-1].strip().isdigit():
            body.pop()  # the next cue's number, with no blank line before it
        if end > start and body:
            cues.append((start, end, "\n".join(body)))
    cues.sort(key=lambda c: c[0])
    return cues


_srt_cache = {}  # path -> ((mtime, size), cues): read again only once the file changes


def read_srt(path):
    """ a subtitle file's cues (parse_srt); UserError when it can't be read or has none """
    name = os.path.basename(path)
    try:
        st = os.stat(path)
        have = _srt_cache.get(path)
        if have is not None and have[0] == (st.st_mtime_ns, st.st_size):
            return have[1]
        if st.st_size > SRT_MAX_BYTES:
            raise UserError("{} is too big to be a subtitle file.".format(name))
        with open(path, "rb") as f:
            data = f.read(SRT_MAX_BYTES + 1)
    except OSError as e:
        raise UserError("Can't read the subtitles {}: {}.".format(name, e.strerror or e))
    cues = parse_srt(decode_text(data))
    if not cues:
        raise UserError("{} has no subtitles in it: is it a SubRip (.srt) file?".format(name))
    _srt_cache[path] = ((st.st_mtime_ns, st.st_size), cues)
    return cues


# the colours of a clip's subtitle files on the timeline (Timeline.subs), in the order of the Subtitles tab
SUBTITLE_COLOURS = ("#5cb8ff", "#c79bff", "#5fd39a", "#ffad5c")


def plain_subtitle(text):
    """ a subtitle's text without its styling tags """
    return re.sub(r"<[^>]*>|\{\\[^}]*\}", "", text)


def subtitle_markup(text):
    """ a subtitle's SubRip text as Pango markup: its italic, bold and underlined parts kept, other tags (font
    colours, ASS overrides) left out """
    text = re.sub(r"\{\\[^}]*\}", "", text)
    out, pos = [], 0
    for m in re.finditer(r"<\s*(/?)\s*([a-zA-Z]+)[^>]*>", text):
        out.append(GLib.markup_escape_text(text[pos:m.start()]))
        if m.group(2).lower() in ("i", "b", "u"):
            out.append("<{}{}>".format(m.group(1), m.group(2).lower()))
        pos = m.end()
    out.append(GLib.markup_escape_text(text[pos:]))
    return "".join(out)


def clip_cues(clip, cues):
    """ the cues (timed from the start of the video file) shown in the clip's kept part, timed from its start:
    those the trim cuts into are cut short with it """
    if clip.is_image:
        return []
    lo = clip.trim_in or 0.0
    hi = clip.trim_out if clip.trim_out is not None else clip.duration
    out = []
    for start, end, text in cues:
        s, e = max(start, lo) - lo, min(end, hi) - lo
        if e - s >= 0.01:
            out.append((s, e, text))
    return out


def align_cues(lists, anchor=0):
    """ several subtitle files' cues side by side, to read them together: rows [(start, [the text in each
    file there, or None])], in time order. Each of the anchor file's cues has a row; another file's cue goes
    in the row of the anchor cue it overlaps most (with any others of its file there, a line apart), so
    files timed differently (made on separate runs, say) still line up; one that overlaps none has its own """
    rows = []
    for s, e, text in sorted(lists[anchor]):
        texts = [[] for _ in lists]
        texts[anchor].append(text)
        rows.append([s, e, texts])
    starts = [r[0] for r in rows]
    alone = []
    for j, cues in enumerate(lists):
        if j == anchor:
            continue
        for s, e, text in sorted(cues):
            best, most = None, 0.0
            k = bisect.bisect_left(starts, e) - 1
            while k >= 0 and starts[k] > s - 60:  # (anchor cues that start before this one ends)
                over = min(e, rows[k][1]) - max(s, rows[k][0])
                if over > most:
                    best, most = k, over
                k -= 1
            if best is not None:
                rows[best][2][j].append(text)
            else:
                texts = [[] for _ in lists]
                texts[j].append(text)
                alone.append([s, e, texts])
    out = sorted(rows + alone, key=lambda r: r[0])
    return [(r[0], ["\n".join(t) if t else None for t in r[2]]) for r in out]


def subtitle_tracks(clips):
    """ the subtitle tracks of a video made of these clips, one for each language (and name) any of them has
    subtitles in, in the order they first come: [{'lang', 'title', 'default', 'cues': [(clip's index, start,
    end, text)]}], times from the start of the clip's kept part. A clip without a track's language has none in
    it there. The default track (shown until the viewer picks another) is the first with a file marked so.
    Reads the files (on the main thread, so a file that can't be read stops the export before it starts:
    UserError); a track with nothing in the kept parts is left out. """
    tracks = {}
    for i, c in enumerate(clips):
        for path, lang, title, default in c.subtitles:
            title = title.strip() or language_name(lang)
            track = tracks.setdefault((lang, title), {'lang': lang, 'title': title, 'default': False, 'cues': []})
            track['default'] |= default
            track['cues'] += [(i,) + cue for cue in clip_cues(c, read_srt(path))]
    kept = [t for t in tracks.values() if t['cues']]
    first = next((t for t in kept if t['default']), None)
    for t in kept:
        t['default'] = t is first
    return kept


def subtitle_names(clip):
    """ the names of the clip's subtitle tracks (their languages, unless named), each once """
    names = []
    for path, lang, title, default in clip.subtitles:
        n = title.strip() or language_name(lang)
        if n not in names:
            names.append(n)
    return names


def srt_time(t):
    ms = max(0, int(round(t * 1000)))
    return "{:02d}:{:02d}:{:02d},{:03d}".format(ms // 3600000, ms // 60000 % 60, ms // 1000 % 60, ms % 1000)


def write_subtitle_track(path, track, offsets):
    """ a track (subtitle_tracks) as a .srt file (UTF-8) timed in the output: offsets[i] is where clip i
    starts in it """
    cues = sorted((offsets[i] + s, offsets[i] + e, text) for i, s, e, text in track['cues'])
    with open(path, "w", encoding="utf-8") as f:
        for n, (s, e, text) in enumerate(cues, 1):
            f.write("{}\n{} --> {}\n{}\n\n".format(n, srt_time(s), srt_time(e), text))


def part_offsets(caps, parts, job):
    """ where each part starts in the joined video: the concat demuxer starts each one where the one before
    ends, its length as the file says (a frame or so off the clip's: its sound is the clip's length exactly,
    its picture is whole frames), so subtitles stay in step however many clips there are """
    offsets = [0.0]
    for p in parts[:-1]:
        length = p['duration']
        try:
            out, _ = job.run([caps.ffprobe, "-v", "error", "-show_entries", "format=duration", "-of", "csv=p=0",
                              p['out']], timeout=60, background=True)
            length = float(out.decode().strip())
        except (UserError, ValueError) as e:
            log("subtitles: the length of {} wasn't read ({}); the clip's is used".format(p['out'], e))
        offsets.append(offsets[-1] + length)
    return offsets


def subtitle_codec(caps):
    """ the subtitle format of the saved video: SubRip, in Matroska """
    if "srt" not in caps.encoders:
        raise UserError("This ffmpeg can't write subtitles (the srt encoder is missing). Remove the subtitles, "
                        "or install a fuller ffmpeg.", install_hint("ffmpeg"))
    return "srt"


# ---------------------------------------------------------------- speech: subtitles from what is said
#
# Transcribe (Cohere Transcribe 2: speech to text with the time of each word), tell speakers apart
# (sherpa-onnx: pyannote's segmentation and a 3D-Speaker voice model), and translate (Mozilla's Firefox
# Translations models, run here in numpy). They run in a Python environment of their own in the speech folder
# (speech_dir: ~/.config/vid-combine), made the first time they are used, with the models downloaded there
# too: this file runs in it as a worker process (speech_worker), so torch never loads into the window's
# process. Only the tools and models are kept there: they hold nothing of anyone's videos. What they make
# (transcripts, plain .srt files, each with the words it was made from beside it in a .json so its lines can
# be laid out again) is in this run's RAM folder (session_dir), and the choices made are only in memory:
# nothing of the videos is left once the app closes. The Subtitles tab adds the .srt files like any other.

SPEECH_LANGS = ("en", "fr", "de", "es", "it", "pt", "nl", "pl", "el", "ar", "zh", "ja", "ko", "vi")  # heard
# the languages Whisper hears (its codes, ISO 639-1 but for Hawaiian, Javanese and Cantonese)
WHISPER_LANGS = tuple("en zh de es ru ko fr ja pt tr pl ca nl ar sv it id hi fi vi he uk el ms cs ro da hu ta no th "
                      "ur hr bg lt la mi ml cy sk te fa lv bn sr az sl kn et mk br eu is hy ne mn bs kk sq sw gl mr pa "
                      "si km sn yo so af oc ka be tg sd gu am yi lo uz fo ht ps tk nn mt sa lb my bo tl mg as tt haw "
                      "ln ha ba jw su yue".split())
UNSPACED_LANGS = ("zh", "ja", "th", "lo", "my")  # written without spaces between words
# key -> (Hugging Face repository, name, what it is like)
TRANSCRIBE_MODELS = {
    "full": ("CohereLabs/cohere-transcribe-2.0", "Transcribe 2", "most accurate"),
    "nano": ("CohereLabs/cohere-transcribe-2.0-nano", "Transcribe 2 Nano", "faster, less accurate"),
    "whisper": ("openai/whisper-large-v3-turbo", "Whisper large-v3 turbo", "many more languages"),
}
DEFAULT_TRANSCRIBE_MODEL = "full"
WHISPER_MODEL = "whisper"  # (for the languages Transcribe 2 doesn't hear)
TRANSCRIBE_MODEL_BYTES = {"nano": 915617602, "full": 4298293756, "whisper": 1622443339}  # (to tell before the download starts)
HF_URL = "https://huggingface.co"
TRANSLATE_REGISTRY_URL = ("https://storage.googleapis.com/moz-fx-translations-data--303e-prod-translations-data"
                          "/db/models.json")
TRANSLATE_REGISTRY_DAYS = 7  # how long the list of translation models is kept before it is read again
# Mozilla's code for a language, where it isn't the ISO 639-1 one
TRANSLATE_CODES = {"no": "nb"}
_SHERPA = "https://github.com/k2-fsa/sherpa-onnx/releases/download/"
SPEAKER_MODELS = {  # file -> (url, the member of the archive it is in, or None, bytes)
    "segmentation.onnx": (_SHERPA + "speaker-segmentation-models/sherpa-onnx-pyannote-segmentation-3-0.tar.bz2",
                          "sherpa-onnx-pyannote-segmentation-3-0/model.onnx", 6958444),
    "voices.onnx": (_SHERPA + "speaker-recongition-models/3dspeaker_speech_campplus_sv_en_voxceleb_16k.onnx",
                    None, 29596979),
}
SPEAKER_THRESHOLD = 0.6  # how unlike two voices must be to be told apart, when the number of speakers isn't given
PIP_ZIPAPP_URL = "https://bootstrap.pypa.io/pip/pip.pyz"
TORCH_CPU_INDEX = "https://download.pytorch.org/whl/cpu"
SPEECH_MIN_PYTHON = (3, 11)
# what each part needs installed in the speech environment
SPEECH_PACKAGES = {
    "transcribe": ("torch>=2.6", "torchaudio>=2.6", "transformers>=5.27,<6", "numpy>=1.24"),
    "translate": ("numpy>=1.24", "sentencepiece>=0.2"),
    "speakers": ("numpy>=1.24", "sherpa-onnx>=1.12,<3"),
    # (not speech: OpenCV, to follow an object, when this Python has none. The contrib build has CSRT)
    "opencv": ("numpy>=1.24", "opencv-contrib-python-headless>=4.5,<5"),
}
SPEECH_PACKAGE_BYTES = {"transcribe": 1400 * 2**20, "translate": 60 * 2**20, "speakers": 80 * 2**20,
                        "opencv": 90 * 2**20}
SPEECH_CUDA_BYTES = 5 * 2**30  # torch for NVIDIA cards instead
# how subtitle lines are laid out (words_to_cues): characters a line (a wide character, as in Chinese, counts
# two), lines on screen at once, and the longest and shortest time a subtitle stays up
DEFAULT_LINES = {"chars": 42, "lines": 2, "longest": 6.0, "shortest": 1.0, "speaker_names": True}
SPEECH_PAUSE = 0.8  # a silence this long (s) ends a subtitle
SENTENCE_PAUSE = 1.5  # and this long, a sentence (to translate)
SENTENCE_ENDS = (".", "?", "!", "…", "。", "？", "！", "؟")
CLAUSE_ENDS = (",", ";", ":", "，", "、", "；", "：", "،")


def speech_dir(*parts):
    """ the folder of the speech tools and what they make: $VIDCOMBINE_AI_DIR, or ~/.config/vid-combine """
    root = os.environ.get("VIDCOMBINE_AI_DIR") or os.path.join(
        os.environ.get("XDG_CONFIG_HOME") or os.path.expanduser("~/.config"), "vid-combine")
    return os.path.join(root, *parts)


def two_letter(code):
    """ the ISO 639-1 code of a language code of LANGUAGES ("eng" -> "en"), or "" """
    for name, t, b, two in LANGUAGES:
        if code in (t, b, two) and two:
            return two
    return ""


def three_letter(two):
    """ the language code (as LANGUAGES has it) of an ISO 639-1 code ("en" -> "eng"), or UNKNOWN_LANGUAGE """
    two = {"nb": "no", "nn": "no"}.get(two, two)
    for name, t, b, two_ in LANGUAGES:
        if two == two_:
            return t
    return UNKNOWN_LANGUAGE


def short_language_name(two):
    return language_name(three_letter(two)) if three_letter(two) != UNKNOWN_LANGUAGE else two


# common words of the languages written in Latin letters, to tell which one a text is in
_COMMON_WORDS = {
    "en": "the and of to is in that it you was for on are with as this be have not they he she we what",
    "fr": "le la les et des est un une que qui pas pour dans ce il je vous ne sur au du nous elle avec",
    "de": "der die und das ist nicht ich sie es ein eine zu den mit von sich auf dem für wir auch",
    "es": "el la de que y los las en un una es por con no para se lo del más pero como está",
    "it": "il di che la e è non un una per sono del della le gli con si ho ma anche questo",
    "pt": "o a de que e do da não um uma os as para com é em no na se mais você está",
    "nl": "de het een en van is dat niet ik je op te zijn met voor er die we ook maar",
    "pl": "i w nie się na to że z jest do jak co ale tak po o czy już ja mi jest",
}
_COMMON = {lang: set(words.split()) for lang, words in _COMMON_WORDS.items()}
_VIETNAMESE = set("ăâđêôơưĂÂĐÊÔƠƯ")


def guess_text_language(text):
    """ which of SPEECH_LANGS a text is in: told by its script (Arabic, Greek, Korean, Japanese, Chinese,
    Vietnamese's letters), or for the other Latin-script ones by their common words; "" when it can't tell """
    counts = collections.Counter()
    letters = 0
    for ch in text:
        o = ord(ch)
        if 0x0600 <= o <= 0x06FF:
            counts["ar"] += 1
        elif 0x0370 <= o <= 0x03FF:
            counts["el"] += 1
        elif 0xAC00 <= o <= 0xD7AF or 0x1100 <= o <= 0x11FF:
            counts["ko"] += 1
        elif 0x3040 <= o <= 0x30FF:
            counts["kana"] += 1
        elif 0x4E00 <= o <= 0x9FFF:
            counts["han"] += 1
        elif 0x1EA0 <= o <= 0x1EF9 or ch in _VIETNAMESE:
            counts["vi"] += 1
        if ch.isalpha():
            letters += 1
    if not letters:
        return ""
    if counts["kana"] > 0.05 * letters:
        return "ja"
    if counts["han"] > 0.3 * letters:
        return "zh"
    for lang in ("ar", "el", "ko"):
        if counts[lang] > 0.3 * letters:
            return lang
    if counts["vi"] > 0.04 * letters:
        return "vi"
    words = re.findall(r"[^\W\d_]+", text.lower())
    if not words:
        return ""
    score = {lang: sum(w in common for w in words) for lang, common in _COMMON.items()}
    best = max(score, key=score.get)
    return best if score[best] else ""


def text_width(text):
    """ how wide text is on screen, in narrow characters: Chinese, Japanese and Korean characters count two """
    return sum(2 if unicodedata.east_asian_width(ch) in "WF" else 1 for ch in text)


def join_words(texts, spaced=True):
    if spaced:
        return " ".join(t for t in texts if t)
    return "".join(texts)


def _ends(text, marks):
    return text.rstrip("\"'”’»)]」』").endswith(marks)


def layout_lines(tokens, spaced, width, max_lines):
    """ a subtitle's words as at most max_lines lines, as even as they can be (a line ends after a comma
    rather than elsewhere, when that is as good), each at most width wide where possible """
    text = join_words(tokens, spaced)
    if text_width(text) <= width or max_lines <= 1 or len(tokens) < 2:
        return [text]
    n = len(tokens)
    widths = [text_width(t) for t in tokens]
    sep = 1 if spaced else 0
    best = None
    # the fewest lines that fit, then the most even split (the longest line as short as it can be)
    for k in range(2, max_lines + 1):
        # dp[j][i]: (cost, splits) of tokens[:i] in j lines
        dp = [{0: (0, ())}] + [dict() for _ in range(k)]
        for j in range(1, k + 1):
            for i in range(j, n + 1):
                for p, (cost, splits) in dp[j - 1].items():
                    if p >= i:
                        continue
                    w = sum(widths[p:i]) + sep * (i - p - 1)
                    c = max(cost, w + (0 if w <= width else 1000 + w))
                    if i < n and not _ends(tokens[i - 1], CLAUSE_ENDS + SENTENCE_ENDS):
                        c += 0.5  # (a little worse than ending the line at a comma)
                    if i not in dp[j] or c < dp[j][i][0]:
                        dp[j][i] = (c, splits + (i,))
        if n in dp[k] and (best is None or dp[k][n][0] < best[0]):
            best = dp[k][n]
            if best[0] < 1000:
                break
    if best is None:
        return [text]
    lines, p = [], 0
    for i in best[1]:
        lines.append(join_words(tokens[p:i], spaced))
        p = i
    return lines


def speaker_label(n):
    return "Speaker {}".format(n + 1)


def words_to_cues(words, lines=None, lang="", speakers=False):
    """ subtitles from timed words [(text, start, end, speaker or None)]: [(start, end, text)]. A subtitle
    ends at a long enough pause, a new speaker (when speakers are told apart), when the next word wouldn't fit
    on its lines, or would keep it up too long; at the end of a sentence once it has been up long enough, and
    at a comma once it is mostly full. With speaker_names, the first subtitle of each turn starts with who
    speaks ("Speaker 1: "). """
    st = dict(DEFAULT_LINES)
    st.update(lines or {})
    width, max_lines = max(8, int(st["chars"])), max(1, int(st["lines"]))
    longest, shortest = max(1.0, float(st["longest"])), max(0.2, float(st["shortest"]))
    spaced = lang not in UNSPACED_LANGS
    cap = width * max_lines
    names = speakers and st.get("speaker_names")
    groups, cur, turn = [], [], None

    def fits(tokens, named):
        """ whether these words go on the lines, broken between words (and after the speaker's name) """
        if named:
            tokens = ["x" * (named - 1) + " " + tokens[0]] + tokens[1:]
        if text_width(join_words(tokens, spaced)) > cap:
            return False
        return all(text_width(l) <= width for l in layout_lines(tokens, spaced, width, max_lines))
    for w in words:
        text, start, end = w[0], w[1], w[2]
        if not text:
            continue
        if cur:
            first, prev = cur[0], cur[-1]
            # (a subtitle that starts a turn starts with the speaker's name too)
            named = len(speaker_label(0)) + 2 if names and len(first) > 3 and first[3] != turn else 0
            used = text_width(join_words([x[0] for x in cur], spaced)) + named
            new_speaker = speakers and len(w) > 3 and w[3] != first[3]
            too_long = not fits([x[0] for x in cur + [w]], named)
            if (new_speaker or too_long or start - prev[2] >= SPEECH_PAUSE or end - first[1] > longest
                    or (_ends(prev[0], SENTENCE_ENDS) and prev[2] - first[1] >= shortest)
                    or (_ends(prev[0], CLAUSE_ENDS) and used >= 0.6 * cap)):
                groups.append(cur)
                turn = cur[-1][3] if len(cur[-1]) > 3 else None
                cur = []
        cur.append(w)
    if cur:
        groups.append(cur)
    cues = []
    last_speaker, order = None, {}
    for k, g in enumerate(groups):
        start = g[0][1]
        end = max(g[-1][2], start + 0.2)
        nxt = groups[k + 1][0][1] if k + 1 < len(groups) else None
        end = max(end, start + shortest, g[-1][2] + 0.3)  # (it stays up a little after the last word)
        if nxt is not None:
            end = min(end, nxt - 0.04)
        end = max(end, g[-1][2], start + 0.1)
        tokens = [x[0] for x in g]
        if speakers and st.get("speaker_names"):
            spk = g[0][3] if len(g[0]) > 3 else None
            if spk is not None and spk != last_speaker:
                order.setdefault(spk, len(order))
                tokens[0] = "{}: {}".format(speaker_label(order[spk]), tokens[0]) if spaced else \
                    "{}：{}".format(speaker_label(order[spk]), tokens[0])
            last_speaker = spk
        cues.append((start, end, "\n".join(layout_lines(tokens, spaced, width, max_lines))))
    return cues


def apply_fixes(words, fixes):
    """ the words with the user's corrections made (fixes: [(wrong, right)], each a word or a few: "Jon" ->
    "John"), matched whatever their case and the punctuation after them (which is kept) """
    rules = []
    for wrong, right in fixes or ():
        parts = [_plain(p) for p in wrong.split()]
        if parts and all(parts):
            rules.append((parts, right))
    if not rules:
        return list(words)
    out, i = [], 0
    while i < len(words):
        for parts, right in rules:
            n = len(parts)
            if i + n <= len(words) and [_plain(w[0]) for w in words[i:i + n]] == parts:
                last = words[i + n - 1]
                tail = re.search(r"[^\w]*$", last[0]).group(0)
                out.append((right + tail, words[i][1], last[2]) + tuple(words[i][3:]))
                i += n
                break
        else:
            out.append(words[i])
            i += 1
    return out


def _plain(text):
    """ a word without its case and punctuation, to compare words by """
    return re.sub(r"[^\w]", "", text.lower())


def sentences_from_words(words):
    """ the words grouped into sentences, to translate one at a time: [[index of a word]]. A sentence ends at
    a full stop (or ?, !…), a long pause, a new speaker, or after 60 words """
    out, cur = [], []
    for i, w in enumerate(words):
        if cur:
            prev = words[cur[-1]]
            if (_ends(prev[0], SENTENCE_ENDS) or w[1] - prev[2] >= SENTENCE_PAUSE or len(cur) >= 60
                    or (len(w) > 3 and len(prev) > 3 and w[3] != prev[3])):
                out.append(cur)
                cur = []
        cur.append(i)
    if cur:
        out.append(cur)
    return out


def split_tokens(text, lang):
    """ text as the units it is laid out and timed by: words, or for Chinese and Japanese, characters (with
    the punctuation after one kept with it) """
    if lang not in UNSPACED_LANGS:
        return text.split()
    out = []
    for ch in text.strip():
        if ch.isspace():
            continue
        if out and (unicodedata.category(ch).startswith("P") or not text_width(ch) > 1 and not ch.isalnum()):
            out[-1] += ch
        else:
            out.append(ch)
    return out


def spread_tokens(tokens, source):
    """ timed words for text that says what the timed words source say (a translation): each token is timed
    by where it is in the text, as a share of it, at that share of the source's speech (so the pauses between
    the source's words stay pauses) """
    if not tokens or not source:
        return []
    sw = [max(1, text_width(w[0])) for w in source]
    total = float(sum(sw))
    bounds, acc = [], 0.0
    for w, n in zip(source, sw):
        bounds.append((acc / total, (acc + n) / total, w[1], w[2]))
        acc += n

    def at(f, starting=False):
        # (where a word of the source ends and the next starts, a token starting there starts with the next)
        for a, b, s, e in bounds:
            if (f < b if starting else f <= b) or (a, b, s, e) == bounds[-1]:
                return s + (e - s) * min(1.0, max(0.0, (f - a) / max(1e-9, b - a)))
        return bounds[-1][3]
    tw = [max(1, text_width(t)) for t in tokens]
    ttotal = float(sum(tw))
    speakers = collections.Counter(w[3] for w in source if len(w) > 3)
    spk = speakers.most_common(1)[0][0] if speakers else None
    out, acc = [], 0.0
    for t, n in zip(tokens, tw):
        s, e = at(acc / ttotal, True), at((acc + n) / ttotal)
        out.append((t, s, max(e, s + 0.01), spk))
        acc += n
    return out


def cue_words(cues, lang):
    """ timed words for subtitles that have no times for their words: each subtitle's words spread over
    its time """
    out = []
    for start, end, text in cues:
        tokens = split_tokens(re.sub(r"<[^>]*>|\{\\[^}]*\}", "", text), lang)
        out += spread_tokens(tokens, [(text, start, end, None)])
    return out


def words_in_cues(words, cues, spaced=True, lines=None):
    """ subtitles timed as the cues are, with the words that fall in each (by the middle of each word) as
    its text, laid out in lines (as many as it takes): for a translation of subtitles that keeps their times """
    st = dict(DEFAULT_LINES)
    st.update(lines or {})
    width = max(8, int(st["chars"]))
    texts = [[] for _ in cues]
    k = 0
    for w in words:
        mid = (w[1] + w[2]) / 2
        while k + 1 < len(cues) and mid >= cues[k + 1][0] - 0.02:
            k += 1
        texts[k].append(w[0])
    out = []
    for (s, e, _), t in zip(cues, texts):
        if t:
            need = -(-text_width(join_words(t, spaced)) // width)
            out.append((s, e, "\n".join(layout_lines(t, spaced, width, max(int(st["lines"]), need)))))
    return out


def assign_speakers(words, segments):
    """ the words with who says each: the speaker whose turn (segments: [(start, end, speaker)]) overlaps
    it most, or the nearest turn's """
    if not segments:
        return [tuple(w[:3]) + (None,) for w in words]
    out = []
    for w in words:
        s, e = w[1], w[2]
        best, best_overlap, nearest = None, 0.0, None
        for a, b, spk in segments:
            overlap = min(e, b) - max(s, a)
            if overlap > best_overlap:
                best, best_overlap = spk, overlap
            gap = max(a - e, s - b, 0)
            if nearest is None or gap < nearest[0]:
                nearest = (gap, spk)
        out.append(tuple(w[:3]) + (best if best is not None else nearest[1],))
    return out


def match_script(units, heard):
    """ the times of a script's units (its words; Chinese and Japanese characters) from the timed words heard
    in the speech, which say about the same: those that match a heard word (the longest runs of matches
    first) take its time; the others share out the time between the matched ones around them. Returns
    [(start, end)] and the runs of unmatched units [(first, last + 1, start, end)] (for a closer look) """
    a = [_plain(u) for u in units]
    b = [_plain(w[0]) for w in heard]
    times = [None] * len(units)
    for i, j, n in difflib.SequenceMatcher(None, a, b, autojunk=False).get_matching_blocks():
        for k in range(n):
            if a[i + k]:
                times[i + k] = (heard[j + k][1], heard[j + k][2])
    runs = []
    i = 0
    end_all = heard[-1][2] if heard else 0.0
    while i < len(units):
        if times[i] is not None:
            i += 1
            continue
        j = i
        while j < len(units) and times[j] is None:
            j += 1
        lo = times[i - 1][1] if i > 0 else None
        hi = times[j][0] if j < len(units) else None
        need = sum(max(1, text_width(u)) for u in units[i:j]) * 0.07  # (seconds: about a character's time)
        if lo is None and hi is None:
            lo, hi = 0.0, max(end_all, need)
        elif lo is None:
            lo = max(0.0, hi - need)
        elif hi is None:
            hi = lo + need
        if hi < lo:
            hi = lo
        widths = [max(1, text_width(u)) for u in units[i:j]]
        total, acc = float(sum(widths)), 0.0
        for k, n in zip(range(i, j), widths):
            times[k] = (lo + (hi - lo) * acc / total, lo + (hi - lo) * (acc + n) / total)
            acc += n
        runs.append((i, j, lo, hi))
        i = j
    return times, runs


def script_units(text, lang):
    """ a script's text as units to time (split_tokens), with which line (subtitle) each is in """
    units, owner = [], []
    for n, line in enumerate(text):
        for t in split_tokens(line, lang):
            units.append(t)
            owner.append(n)
    return units, owner


def retime_cues(cues, times, owner):
    """ subtitles with the times of their words: each from its first word's start to its last's end (and up
    a little longer, until the next one) """
    spans = {}
    for (s, e), n in zip(times, owner):
        a, b = spans.get(n, (s, e))
        spans[n] = (min(a, s), max(b, e))
    out = []
    for n, (start, end, text) in enumerate(cues):
        if n in spans:
            out.append([spans[n][0], spans[n][1], text])
    out.sort(key=lambda c: c[0])
    for k, c in enumerate(out):
        nxt = out[k + 1][0] if k + 1 < len(out) else None
        c[1] = max(c[1], c[0] + 0.3)
        if nxt is not None:
            c[1] = max(min(c[1] + 0.3, nxt - 0.04), min(c[1], nxt - 0.04), c[0] + 0.1)
        else:
            c[1] += 0.3
    return [tuple(c) for c in out]


def write_srt(path, cues):
    """ subtitles [(start, end, text)] as a SubRip file (UTF-8), written whole or not at all """
    tmp = path + ".part"
    with open(tmp, "w", encoding="utf-8") as f:
        for n, (s, e, text) in enumerate(cues, 1):
            f.write("{}\n{} --> {}\n{}\n\n".format(n, srt_time(s), srt_time(e), text.strip("\n")))
    os.replace(tmp, path)
    _srt_cache.pop(path, None)


def read_json(path, default=None):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return default


_speech_choices = {}  # what save_speech_settings was given this run


def speech_settings():
    """ the speech choices made this run: the line layout, word fixes, and what was picked last. Only in
    memory: they go when the app closes (word fixes are words of the videos, and the rest says what they were) """
    s = dict(_speech_choices)
    lines = dict(DEFAULT_LINES)
    lines.update({k: v for k, v in (s.get("lines") or {}).items() if k in DEFAULT_LINES})
    s["lines"] = lines
    s["fixes"] = [tuple(f) for f in s.get("fixes") or () if isinstance(f, (list, tuple)) and len(f) == 2]
    return s


def save_speech_settings(**changes):
    """ remember speech choices for the rest of this run (not on disk) """
    _speech_choices.update(changes)


def parse_fixes(text):
    """ word fixes from the lines "wrong = right" (or "wrong -> right") """
    out = []
    for line in text.splitlines():
        m = re.match(r"\s*(.+?)\s*(?:=|->|→)\s*(.*?)\s*$", line)
        if m and m.group(1).strip():
            out.append((m.group(1), m.group(2)))
    return out


def fixes_text(fixes):
    return "\n".join("{} = {}".format(a, b) for a, b in fixes)


def subtitle_meta_path(srt):
    return srt + ".json"


def made_subtitles_dir():
    """ where the subtitles the speech tools make, and copies of others with their text edited, are kept:
    this run's RAM folder, so they go when the app closes (a file's Save As… keeps a copy, an export has them) """
    return session_dir("subtitles")


def is_made_subtitles(path):
    """ was this subtitle file made here (by the speech tools, or an edited copy)? """
    try:
        d = made_subtitles_dir()
    except (UserError, Cancelled):
        return False
    return bool(path) and os.path.dirname(os.path.abspath(path)) == os.path.abspath(d)


def subtitle_meta(srt):
    """ what a subtitle file the speech tools made was made from (its .json beside it), or None for any
    other file """
    if not is_made_subtitles(srt):
        return None
    meta = read_json(subtitle_meta_path(srt))
    return meta if isinstance(meta, dict) and meta.get("words") is not None else None


def new_subtitle_path(clip_path, tag):
    """ a new file for subtitles of a video made here ("Film.en.srt", or "Film.en.2.srt"...), in RAM """
    d = made_subtitles_dir()
    stem = safe_stem(os.path.splitext(os.path.basename(clip_path))[0], "video")[:80]
    for n in itertools.count(1):
        p = os.path.join(d, "{}.{}{}.srt".format(stem, tag, "" if n == 1 else ".{}".format(n)))
        if not os.path.exists(p) and not os.path.exists(p + ".part"):
            return p


def make_speech_subtitles(path, meta, lines=None, fixes=None):
    """ (re)write a speech subtitle file from its meta (its words, language, whether speakers are told
    apart): laid out with lines, the fixes made. Returns its cues. """
    st = speech_settings()
    lines = lines or st["lines"]
    fixes = st["fixes"] if fixes is None else fixes
    words = [tuple(w) for w in meta["words"]]
    words = apply_fixes(words, fixes)
    lang = meta.get("lang", "")
    if meta.get("keep_text") and meta.get("cues"):  # (a script's own subtitles, retimed)
        cues = [tuple(c) for c in meta["cues"]]
    elif meta.get("cues"):  # (keeps the times of the subtitles it was made from)
        cues = words_in_cues(words, [tuple(c) for c in meta["cues"]], lang not in UNSPACED_LANGS, lines)
    else:
        cues = words_to_cues(words, lines, lang, speakers=bool(meta.get("speakers")))
    if not cues:
        raise UserError("No words were heard in it.")
    write_srt(path, cues)
    meta = dict(meta, lines=lines, edited=False)
    write_json(subtitle_meta_path(path), meta)
    return cues


def mark_subtitles_edited(path):
    meta = subtitle_meta(path)
    if meta is not None and not meta.get("edited"):
        meta["edited"] = True
        write_json(subtitle_meta_path(path), meta)


# ----- the speech environment: Python packages and models, downloaded the first time they are needed

_speech_setup_lock = threading.Lock()


def speech_python():
    """ the speech environment's Python """
    return speech_dir("python", "bin", "python")


def speech_installed():
    """ the parts (SPEECH_PACKAGES) installed in the speech environment, as they were asked for """
    marker = read_json(speech_dir("python", "installed.json"), {})
    if not os.path.exists(speech_python()) or not isinstance(marker, dict):
        return set()
    return {part for part, pkgs in SPEECH_PACKAGES.items() if marker.get(part) == list(pkgs)}


_nvidia = []


def has_nvidia():
    """ an NVIDIA card with its driver: torch is installed with CUDA then (asked once) """
    if not _nvidia:
        smi = shutil.which("nvidia-smi")
        try:
            _nvidia.append(bool(smi) and subprocess.run([smi, "-L"], capture_output=True, timeout=10).returncode == 0)
        except (OSError, subprocess.SubprocessError):
            _nvidia.append(False)
    return _nvidia[0]


def base_python():
    """ a Python new enough to make the speech environment with: this one, or another on the PATH """
    names = [sys.executable] + ["python3.{}".format(n) for n in range(15, SPEECH_MIN_PYTHON[1] - 1, -1)] + ["python3"]
    for name in names:
        exe = name if os.path.isabs(name or "") else shutil.which(name or "")
        if not exe:
            continue
        try:
            out = subprocess.run([exe, "-c", "import sys; print(sys.version_info[0], sys.version_info[1])"],
                                 capture_output=True, timeout=20, text=True)
            if out.returncode == 0 and tuple(int(x) for x in out.stdout.split()) >= SPEECH_MIN_PYTHON:
                return exe
        except (OSError, ValueError, subprocess.SubprocessError):
            continue
    raise UserError("The speech tools need Python {}.{} or newer, which wasn't found.".format(*SPEECH_MIN_PYTHON),
                    install_hint("python"))


def model_languages(key):
    """ the languages (ISO 639-1) a speech model (of TRANSCRIBE_MODELS) hears """
    return WHISPER_LANGS if key == WHISPER_MODEL else SPEECH_LANGS


def model_for_language(key, lang):
    """ the speech model to use for lang: key, unless it doesn't hear lang and Whisper does """
    return WHISPER_MODEL if lang and lang not in model_languages(key) and lang in WHISPER_LANGS else key


def transcribe_model_dir(key):
    return speech_dir("models", "transcribe", key)


def transcribe_model_ready(key):
    manifest = read_json(os.path.join(transcribe_model_dir(key), "files.json"))
    if not isinstance(manifest, list):
        return False
    return all(os.path.getsize(os.path.join(transcribe_model_dir(key), f["path"])) == f["size"]
               if os.path.exists(os.path.join(transcribe_model_dir(key), f["path"])) else False for f in manifest)


def speaker_models_ready():
    return all(os.path.exists(speech_dir("models", "speakers", name)) for name in SPEAKER_MODELS)


def translate_registry(job=None, refresh=False):
    """ Mozilla's list of translation models ({'models': {"fr-en": [...]}, 'baseUrl'}), read again once a
    week; the copy kept is used while it can't be read. None when there is none. """
    path = speech_dir("models", "translate", "models.json")
    have = read_json(path)
    fresh = have is not None and time.time() - os.path.getmtime(path) < TRANSLATE_REGISTRY_DAYS * 86400
    if have is not None and (fresh or job is None) and not refresh:
        return have
    if job is None:
        return have
    try:
        os.makedirs(os.path.dirname(path), exist_ok=True)
        download(TRANSLATE_REGISTRY_URL, path, job)
        return read_json(path) or have
    except UserError as e:
        log("the list of translation models wasn't read:", e)
        return have


def translate_entry(registry, src, dst):
    """ the model Firefox uses to translate src to dst (ISO 639-1 codes), from the registry, or None """
    if not registry:
        return None
    entries = registry.get("models", {}).get("{}-{}".format(TRANSLATE_CODES.get(src, src), TRANSLATE_CODES.get(dst, dst)))
    if not entries:
        return None
    rank = {"Release Desktop": 0, "Release": 1, "Beta": 2, "Nightly": 3}
    usable = [e for e in entries if e.get("releaseStatus") in rank]
    return min(usable, key=lambda e: rank[e["releaseStatus"]]) if usable else None


def translation_steps(src, dst):
    """ the translations (src, dst) a translation is made of: through English when neither is English """
    if src == dst:
        return []
    if "en" in (src, dst):
        return [(src, dst)]
    return [(src, "en"), ("en", dst)]


def can_translate(registry, src, dst):
    return src != dst and all(translate_entry(registry, a, b) for a, b in translation_steps(src, dst))


def translate_targets(registry, src=None):
    """ the languages (ISO 639-1, of LANGUAGES) there are translations into (from src) """
    out = []
    for name, t, b, two in LANGUAGES:
        if two and two != src and (can_translate(registry, src, two) if src else
                                   two == "en" or translate_entry(registry, "en", two)):
            out.append(two)
    return out


def translate_pair_dir(src, dst):
    return speech_dir("models", "translate", "{}-{}".format(src, dst))


def translate_pair_ready(src, dst):
    return os.path.exists(os.path.join(translate_pair_dir(src, dst), "files.json"))


def speech_downloads(parts, model=None, translations=(), registry=None):
    """ what using the speech tools for these parts would download first: [(what, bytes)] """
    out = []
    have = speech_installed()
    missing = [p for p in parts if p not in have]
    if missing:
        cuda = "transcribe" in missing and has_nvidia()
        size = sum(SPEECH_PACKAGE_BYTES[p] for p in missing) + (SPEECH_CUDA_BYTES if cuda else 0)
        out.append(("Python packages ({})".format(", ".join(
            {"transcribe": "torch, transformers", "translate": "sentencepiece", "speakers": "sherpa-onnx",
             "opencv": "OpenCV"}[p]
            for p in missing)), size))
    if model and not transcribe_model_ready(model):
        out.append(("The {} speech model".format(TRANSCRIBE_MODELS[model][1]), TRANSCRIBE_MODEL_BYTES[model]))
    if "speakers" in parts and not speaker_models_ready():
        out.append(("Speaker models", sum(v[2] for v in SPEAKER_MODELS.values())))
    for src, dst in translations:
        for a, b in translation_steps(src, dst):
            if not translate_pair_ready(a, b):
                e = translate_entry(registry, a, b)
                size = e["files"]["model"].get("uncompressedSize", 40 * 2**20) if e else 40 * 2**20
                out.append(("Translation from {} to {}".format(short_language_name(a), short_language_name(b)),
                            int(size * 1.2)))
    return out


def download(url, dst, job, on_progress=None, sha256=None, size=None, gunzip=False):
    """ download url to the file dst (whole or not at all: to dst.part, then renamed; a .part left by an
    earlier try is carried on from where it stopped). sha256: what its contents must hash to. gunzip: it is
    gzip-compressed; dst gets it uncompressed (then not carried on). """
    import urllib.request
    import urllib.error
    tmp = dst + ".part"
    have = os.path.getsize(tmp) if os.path.exists(tmp) and not gunzip else 0
    headers = {"User-Agent": "vid-combine/{}".format(VERSION)}
    if have:
        headers["Range"] = "bytes={}-".format(have)
    try:
        resp = urllib.request.urlopen(urllib.request.Request(url, headers=headers), timeout=60)
    except urllib.error.HTTPError as e:
        if e.code == 416 and have:  # (all there already)
            resp, have = None, have
        else:
            raise UserError("Couldn't download {}: {} {}.".format(os.path.basename(dst), e.code, e.reason), url)
    except (urllib.error.URLError, OSError) as e:
        raise UserError("Couldn't download {}: {}. Are you online?".format(
            os.path.basename(dst), getattr(e, "reason", None) or e), url)
    h = hashlib.sha256()
    if have:
        with open(tmp, "rb") as f:
            for block in iter(lambda: f.read(2**20), b""):
                h.update(block)
    if resp is not None:
        if have and resp.status != 206:  # (it started again from the beginning)
            have, h = 0, hashlib.sha256()
        total = (int(resp.headers.get("Content-Length") or 0) + have) or size or 0
        counted = _Counted(resp, have)
        src = counted
        if gunzip:
            import gzip
            src = gzip.GzipFile(fileobj=counted)
        try:
            with open(tmp, "ab" if have else "wb") as f:
                while True:
                    job.check()
                    block = src.read(2**20)
                    if not block:
                        break
                    f.write(block)
                    h.update(block)
                    if on_progress and total:
                        on_progress(min(1.0, counted.n / total), counted.n, total)
        except (OSError, EOFError) as e:
            raise UserError("Couldn't download {}: {}.".format(os.path.basename(dst), getattr(e, "strerror", None) or e), url)
        finally:
            resp.close()
    if sha256 and h.hexdigest() != sha256:
        os.remove(tmp)
        raise UserError("The download of {} was damaged (its checksum is wrong). Try again.".format(
            os.path.basename(dst)), url)
    os.replace(tmp, dst)


class _Counted:
    """ a file read through, counting the bytes read (n) """
    def __init__(self, f, n=0):
        self.f, self.n = f, n

    def read(self, size=-1):
        data = self.f.read(size)
        self.n += len(data)
        return data


class Progress:
    """ a share of the progress of a task of several steps: step(weight) starts the next one, f(x) reports
    how far into it (0..1) it is; on_progress gets (fraction of the whole, what is being done) """
    def __init__(self, on_progress, weights):
        self.on_progress, self.total = on_progress, float(sum(weights.values()) or 1)
        self.weights, self.done, self.cur, self.text = weights, 0.0, None, ""

    def step(self, name, text):
        if self.cur is not None:
            self.done += self.weights.get(self.cur, 0)
        self.cur, self.text = name, text
        self.f(0.0)

    def f(self, x, text=None):
        if text:
            self.text = text
        w = self.weights.get(self.cur, 0)
        self.on_progress(min(1.0, (self.done + w * max(0.0, min(1.0, x))) / self.total), self.text)

    def finish(self, text="Done"):
        self.on_progress(1.0, text)


def setup_speech(job, parts, model=None, translations=(), progress=None):
    """ install what using the speech tools for these parts needs: the environment and its packages, the
    transcribe model, the speaker models, the translation models of translations [(src, dst)].
    progress(fraction, text). One setup at a time. """
    progress = progress or (lambda f, text: None)
    with _speech_setup_lock:
        job.check()
        have = speech_installed()
        missing = [p for p in parts if p not in have]
        if missing:
            _install_packages(job, missing, progress)
        if model and not transcribe_model_ready(model):
            _download_transcribe_model(job, model, progress)
        if "speakers" in parts and not speaker_models_ready():
            _download_speaker_models(job, progress)
        if translations:
            registry = translate_registry(job)
            for src, dst in translations:
                for a, b in translation_steps(src, dst):
                    if not translate_pair_ready(a, b):
                        _download_translation(job, registry, a, b, progress)


def _install_packages(job, parts, progress):
    env = speech_dir("python")
    py = speech_python()
    os.makedirs(speech_dir(), exist_ok=True)
    if not os.path.exists(py):
        progress(0.0, "Making a Python environment for the speech tools…")
        base = base_python()
        try:
            job.run([base, "-m", "venv", env], timeout=600)
        except UserError:  # (no ensurepip: Debian's Python without python3-venv, say)
            shutil.rmtree(env, ignore_errors=True)
            job.run([base, "-m", "venv", "--without-pip", env], timeout=600)
    try:
        job.run([py, "-m", "pip", "--version"], timeout=120)
        pip = [py, "-m", "pip"]
    except UserError:
        pyz = speech_dir("pip.pyz")
        if not os.path.exists(pyz):
            progress(0.0, "Downloading pip…")
            download(PIP_ZIPAPP_URL, pyz, job)
        pip = [py, pyz]
    marker = read_json(os.path.join(env, "installed.json"), {})
    marker = marker if isinstance(marker, dict) else {}
    cuda = "transcribe" in parts and has_nvidia()
    for n, part in enumerate(parts):
        pkgs = list(SPEECH_PACKAGES[part])
        torch = [p for p in pkgs if re.match(r"(torch|torchaudio)\b", p)]
        rest = [p for p in pkgs if p not in torch]
        steps = []
        if torch:  # (torch for the processor only, a tenth the size, unless there is an NVIDIA card)
            steps.append(torch + ([] if cuda else ["--index-url", TORCH_CPU_INDEX]))
        if rest:
            steps.append(rest)
        for k, args in enumerate(steps):
            text = "Installing {}…".format(", ".join(re.split(r"[<>=]", p)[0] for p in args if not p.startswith("-")
                                                     and "://" not in p))
            progress(0.0, text)
            _pip(job, pip + ["install", "--disable-pip-version-check", "--progress-bar", "raw"] + args,
                 lambda f: progress(f, text))
        marker[part] = list(SPEECH_PACKAGES[part])
        write_json(os.path.join(env, "installed.json"), marker)


def _pip(job, cmd, on_progress):
    """ run pip, reporting how far the download of each package is ("Progress n of m" lines) """
    p = job.popen(cmd, background=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                  universal_newlines=True, errors="replace", bufsize=1)
    tail = deque(maxlen=200)
    try:
        for line in p.stdout:
            tail.append(line.rstrip("\n"))
            m = re.match(r"\s*Progress (\d+) of (\d+)", line)
            if m and int(m.group(2)):
                on_progress(int(m.group(1)) / int(m.group(2)))
        p.wait()
    finally:
        job._release(p)
    job.check()
    if p.returncode != 0:
        why = next((l.strip() for l in reversed(tail) if l.strip().startswith("ERROR")), "pip failed.")
        raise UserError("The speech tools couldn't be installed: {}".format(why),
                        "\n".join(tail)[-6000:] + "\n\n$ " + shlex.join(cmd))


def _download_transcribe_model(job, key, progress):
    import urllib.request
    import urllib.error
    repo = TRANSCRIBE_MODELS[key][0]
    d = transcribe_model_dir(key)
    os.makedirs(d, exist_ok=True)
    text = "Downloading the {} speech model…".format(TRANSCRIBE_MODELS[key][1])
    progress(0.0, text)
    try:
        req = urllib.request.Request("{}/api/models/{}/tree/main?recursive=1".format(HF_URL, repo),
                                     headers={"User-Agent": "vid-combine/{}".format(VERSION)})
        with urllib.request.urlopen(req, timeout=60) as resp:
            listing = json.loads(resp.read().decode("utf-8"))
    except (urllib.error.URLError, OSError, ValueError) as e:
        raise UserError("The speech model's files couldn't be listed: {}. Are you online?".format(
            getattr(e, "reason", None) or e))
    files = [{"path": f["path"], "size": f.get("size", 0), "sha256": (f.get("lfs") or {}).get("oid")}
             for f in listing if f.get("type") == "file" and not f["path"].startswith(("assets/", "tests/", "."))
             and f["path"] not in ("README.md", "fp8_scales.safetensors")]
    total = float(sum(f["size"] for f in files) or 1)
    done = 0
    for f in files:
        dst = os.path.join(d, f["path"])
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        if not (os.path.exists(dst) and os.path.getsize(dst) == f["size"]):
            download("{}/{}/resolve/main/{}".format(HF_URL, repo, f["path"]), dst, job,
                     lambda x, got, size, base=done: progress((base + got) / total, text),
                     sha256=f["sha256"], size=f["size"])
        done += f["size"]
        progress(done / total, text)
    write_json(os.path.join(d, "files.json"), files)


def _download_speaker_models(job, progress):
    import tarfile
    d = speech_dir("models", "speakers")
    os.makedirs(d, exist_ok=True)
    text = "Downloading the speaker models…"
    for name, (url, member, size) in SPEAKER_MODELS.items():
        dst = os.path.join(d, name)
        if os.path.exists(dst):
            continue
        tmp = dst + ".download"
        download(url, tmp, job, lambda f, got, total: progress(f, text), size=size)
        if member:
            with tarfile.open(tmp) as tar:
                src = tar.extractfile(member)
                if src is None:
                    raise UserError("The speaker model download has no {}.".format(member), url)
                with open(dst + ".part", "wb") as out:
                    shutil.copyfileobj(src, out)
            os.replace(dst + ".part", dst)
            os.remove(tmp)
        else:
            os.replace(tmp, dst)


def _download_translation(job, registry, src, dst, progress):
    entry = translate_entry(registry, src, dst)
    if entry is None:
        raise UserError("There is no translation from {} to {}.".format(short_language_name(src),
                                                                       short_language_name(dst)))
    d = translate_pair_dir(src, dst)
    os.makedirs(d, exist_ok=True)
    text = "Downloading the translation from {} to {}…".format(short_language_name(src), short_language_name(dst))
    names = {"model": "model.bin", "lexicalShortlist": "shortlist.bin", "vocab": "vocab.spm",
             "srcVocab": "source.spm", "trgVocab": "target.spm"}
    files = [(k, f) for k, f in entry["files"].items() if k in names]
    for n, (kind, f) in enumerate(files):
        out = os.path.join(d, names[kind])
        download("{}/{}".format(registry.get("baseUrl", "").rstrip("/"), f["path"]), out, job,
                 lambda x, got, total, n=n: progress((n + x) / len(files), text),
                 sha256=f.get("uncompressedHash"), gunzip=f["path"].endswith(".gz"))
    write_json(os.path.join(d, "files.json"), {"entry": entry, "files": [names[k] for k, f in files]})


def translation_files(src, dst):
    d = translate_pair_dir(src, dst)
    vocab = os.path.join(d, "vocab.spm")
    return {"model": os.path.join(d, "model.bin"), "shortlist": os.path.join(d, "shortlist.bin"),
            "source": vocab if os.path.exists(vocab) else os.path.join(d, "source.spm"),
            "target": vocab if os.path.exists(vocab) else os.path.join(d, "target.spm")}


# ----- running the worker, and what it made

def run_speech_worker(payload, job, on_progress=None):
    """ run the speech worker (speech_worker) in the speech environment with payload (JSON on its stdin),
    passing on its progress ("p <fraction> [text]" lines); returns what it wrote to payload['out'] """
    cmd = [speech_python(), SCRIPT_PATH, "--speech-worker"]
    threads = max(1, (os.cpu_count() or 2) - 1)
    # whatever the libraries keep for themselves (temporary files, caches: of the sound, say) is in RAM too
    scratch = session_dir("speech-scratch")
    env = dict(os.environ, HF_HUB_OFFLINE="1", TRANSFORMERS_OFFLINE="1", TRANSFORMERS_VERBOSITY="error",
               TOKENIZERS_PARALLELISM="false", OPENBLAS_NUM_THREADS=str(min(4, threads)),
               OMP_NUM_THREADS=str(threads), PYTHONNOUSERSITE="1", TMPDIR=scratch, TEMP=scratch, TMP=scratch,
               XDG_CACHE_HOME=scratch, HF_HOME=os.path.join(scratch, "hf"), TRITON_CACHE_DIR=os.path.join(scratch, "triton"),
               PYTHONDONTWRITEBYTECODE="1")
    payload = dict(payload, threads=threads)
    out = payload["out"]
    p = job.popen(cmd, background=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                  universal_newlines=True, errors="replace", bufsize=1, env=env)
    err_lines = deque(maxlen=300)
    reader = threading.Thread(target=lambda: err_lines.extend(l.rstrip("\n") for l in p.stderr),
                              daemon=True, name="speech-stderr")
    reader.start()
    why = None
    try:
        try:
            p.stdin.write(json.dumps(payload))
            p.stdin.close()
        except (BrokenPipeError, OSError):
            pass
        for line in p.stdout:
            if line.startswith("p "):
                parts = line[2:].rstrip("\n").split(" ", 1)
                try:
                    if on_progress:
                        on_progress(float(parts[0]), parts[1] if len(parts) > 1 else None)
                except ValueError:
                    pass
            elif line.startswith("e "):
                why = line[2:].strip() or None
        p.wait()
    finally:
        _kill(p)
        p.wait()
        job._release(p)
    reader.join(5)
    job.check()
    if p.returncode != 0:
        raise UserError(why or "The speech tools failed.", "\n".join(err_lines)[-8000:] + "\n\n$ " + shlex.join(cmd))
    result = read_json(out)
    if result is None:
        raise UserError("The speech tools gave no result.", "\n".join(err_lines)[-8000:])
    return result


def transcript_key(clip, model, mode, language):
    return hashlib.sha1("{}|{}|{}|{}|{}".format(file_identity(clip.path), clip.audio_index, model, mode,
                                                language or "auto").encode()).hexdigest()[:20]


def transcribe_clip(job, clip, ffmpeg, model, mode, language, on_progress):
    """ the words said in the clip's sound (all of it, so its trims can change): the transcript kept from
    before in this run (in RAM), or made now (speech_worker). {'words': [[text, start, end]], 'language': ISO 639-1} """
    path = os.path.join(session_dir("transcripts"), transcript_key(clip, model, mode, language) + ".json")
    have = read_json(path)
    if isinstance(have, dict) and have.get("words") is not None:
        on_progress(1.0, None)
        return have
    os.makedirs(os.path.dirname(path), exist_ok=True)
    result = run_speech_worker({"task": "transcribe", "ffmpeg": ffmpeg, "path": clip.path,
                                "stream": clip.audio_index, "duration": clip.duration,
                                "model": transcribe_model_dir(model), "language": language or None, "mode": mode,
                                "out": path + ".part"}, job, on_progress)
    if not result.get("language"):
        result["language"] = language or guess_text_language(" ".join(w[0] for w in result["words"])) or ""
    write_json(path, result)
    os.remove(path + ".part")
    return result


def speakers_of_clip(job, clip, ffmpeg, count, on_progress):
    """ who speaks when in the clip's sound: [[start, end, speaker]]; count speakers, or -1 for any number """
    key = hashlib.sha1("{}|{}|speakers|{}".format(file_identity(clip.path), clip.audio_index, count)
                       .encode()).hexdigest()[:20]
    path = os.path.join(session_dir("transcripts"), key + ".speakers.json")
    have = read_json(path)
    if isinstance(have, dict) and have.get("segments") is not None:
        on_progress(1.0, None)
        return have["segments"]
    os.makedirs(os.path.dirname(path), exist_ok=True)
    result = run_speech_worker({"task": "speakers", "ffmpeg": ffmpeg, "path": clip.path, "stream": clip.audio_index,
                                "segmentation": speech_dir("models", "speakers", "segmentation.onnx"),
                                "voices": speech_dir("models", "speakers", "voices.onnx"), "count": count,
                                "threshold": SPEAKER_THRESHOLD, "out": path + ".part"}, job, on_progress)
    write_json(path, result)
    os.remove(path + ".part")
    return result["segments"]


def translate_texts(job, texts, src, dst, on_progress):
    """ texts translated from src to dst (through English when neither is), by the speech worker """
    steps = [dict(translation_files(a, b), src=a, dst=b) for a, b in translation_steps(src, dst)]
    if not steps or not texts:
        return list(texts)
    out = os.path.join(session_dir("speech"), "translation-{}.json".format(next(_speech_seq)))
    result = run_speech_worker({"task": "translate", "steps": steps, "texts": list(texts), "out": out}, job,
                               on_progress)
    os.remove(out)
    return result["texts"]


_speech_seq = itertools.count(1)


def translated_words(job, words, src, dst, on_progress):
    """ the words, translated: each sentence (sentences_from_words) translated, and its translation timed
    over the time its words were said (spread_tokens) """
    sentences = sentences_from_words(words)
    spaced = src not in UNSPACED_LANGS
    texts = [join_words([words[i][0] for i in s], spaced) for s in sentences]
    done = translate_texts(job, texts, src, dst, on_progress)
    out = []
    for s, text in zip(sentences, done):
        out += spread_tokens(split_tokens(text, dst), [words[i] for i in s])
    return out


def read_script(path):
    """ a script to time: a .srt file's subtitles [(start, end, text)], or a text file's paragraphs (blank
    lines between them; or lines, when there are none) as subtitles not yet timed (0, 0, text) """
    if path.lower().endswith(".srt"):
        return read_srt(path), True
    try:
        with open(path, "rb") as f:
            text = decode_text(f.read(SRT_MAX_BYTES + 1)[:SRT_MAX_BYTES])
    except OSError as e:
        raise UserError("Can't read the script {}: {}.".format(os.path.basename(path), e.strerror or e))
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    parts = [p for p in re.split(r"\n\s*\n", text) if p.strip()]
    if len(parts) <= 1:
        parts = [p for p in text.split("\n") if p.strip()]
    if not parts:
        raise UserError("The script {} has no text in it.".format(os.path.basename(path)))
    return [(0.0, 0.0, " ".join(p.split())) for p in parts], False


def time_script(job, clip, caps, cues, lang, heard, P):
    """ timed units of a script's text [(unit, start, end)], and the units' subtitles: matched to the words
    heard (match_script), with the runs that didn't match timed by aligning their text to their stretch of the
    sound, where it is short enough """
    units, owner = script_units([c[2] for c in cues], lang)
    if not units:
        raise UserError("The script has no words in it.")
    times, runs = match_script(units, heard)
    spaced = lang not in UNSPACED_LANGS
    pieces = [(max(0.0, lo - 0.25), hi + 0.25, join_words(units[i:j], spaced), i, j)
              for i, j, lo, hi in runs if 0.2 <= hi - lo <= 30 and spaced]
    # (aligning known text is Transcribe 2's: with Whisper, by one of them that is downloaded, if any)
    aligner = P.model if P.model != WHISPER_MODEL else next(
        (k for k in TRANSCRIBE_MODELS if k != WHISPER_MODEL and transcribe_model_ready(k)), None)
    if pieces and aligner and lang in SPEECH_LANGS:
        P.step("align", "Timing the script…")
        out = os.path.join(session_dir("speech"), "align-{}.json".format(next(_speech_seq)))
        try:
            result = run_speech_worker({"task": "align", "ffmpeg": caps.ffmpeg, "path": clip.path,
                                        "stream": clip.audio_index, "model": transcribe_model_dir(aligner),
                                        "language": lang, "pieces": [p[:3] for p in pieces], "out": out},
                                       job, P.f)
            for (_s, _e, _text, i, j), words in zip(pieces, result["pieces"]):
                if words and len(words) == j - i:
                    for k, w in zip(range(i, j), words):
                        times[k] = (w[1], w[2])
        except UserError as e:  # (they keep their shared-out times)
            log("the script's unmatched words weren't aligned:", e, e.details or "")
        finally:
            if os.path.exists(out):
                os.remove(out)
    return [(u, s, e) for u, (s, e) in zip(units, times)], owner


def run_speech_request(job, clip, caps, req, progress, others=()):
    """ do what the speech tools were asked for the clip (in a background thread): req is
    {'kind': 'transcribe', 'model', 'language' (ISO 639-1 or None to detect), 'mode', 'speakers' (0: don't
    tell them apart; -1: any number; or how many), 'translate' (ISO 639-1 or None), 'script' (a file to time
    rather than recognize the words, or None)}; {'kind': 'translate', 'source' (a subtitle file), 'lang'
    (its language code), 'to'}; or {'kind': 'retime', 'source', 'lang', 'model'}. others: the clip's subtitles
    (to name new tracks apart from them). Returns the subtitles to add: [((path, lang, title, default),
    the file it replaces or None)]. progress(fraction, text). """
    kind = req["kind"]
    model = req.get("model") or DEFAULT_TRANSCRIBE_MODEL
    st = speech_settings()
    if kind == "translate":
        meta = subtitle_meta(req["source"])
        src = (meta or {}).get("lang") or two_letter(req.get("lang") or "")
        if not src:
            src = guess_text_language(" ".join(c[2] for c in read_srt(req["source"])))
        if not src:
            raise UserError("Which language these subtitles are in isn't known: pick it first.")
        translations, parts = [(src, req["to"])], ["translate"]
    else:
        lang = req.get("language") or (two_letter(req.get("lang") or "") if kind == "retime" else None)
        model = model_for_language(model, lang)
        lang = lang if lang in model_languages(model) else None
        script = req.get("script") if kind == "transcribe" else req["source"]
        parts = ["transcribe"] + (["speakers"] if req.get("speakers") else [])
        translations = []
        if req.get("translate"):
            translations = [(lang, req["translate"])] if lang else []
            parts.append("translate")
    registry = translate_registry() if translations else None
    downloads = speech_downloads(parts, model if kind != "translate" else None, translations, registry)
    weights = {"setup": 3 if downloads else 0, "transcribe": 6, "speakers": 2, "align": 1, "translate": 2}
    P = Progress(progress, {k: v for k, v in weights.items()
                            if k != "speakers" or req.get("speakers")})
    P.model = model
    P.step("setup", "Getting the speech tools…")
    if kind == "translate":
        setup_speech(job, parts, None, translations, P.f)
    else:
        # (the translation models are got once the language is known: below)
        setup_speech(job, parts, model, translations, P.f)
    names = {(sub[1], (sub[2] or "").strip() or language_name(sub[1])) for sub in others}

    def title_for(lang3, what):
        """ "" (the language's name) unless a track of the clip is called that already """
        if (lang3, language_name(lang3)) in names:
            return "{} ({})".format(language_name(lang3), what)
        return ""
    out = []
    if kind == "translate":
        P.step("translate", "Translating…")
        if meta and not meta.get("edited"):
            words = apply_fixes([tuple(w) for w in meta["words"]], st["fixes"])
            keep = meta.get("cues")
            speakers = bool(meta.get("speakers"))
        else:
            keep = read_srt(req["source"])
            words = cue_words(keep, src)
            speakers = False
        dst = req["to"]
        words = translated_words(job, words, src, dst, P.f)
        path = new_subtitle_path(clip.path, dst)
        make_speech_subtitles(path, {"version": 1, "kind": "translation", "source": clip.path, "from": src,
                                     "lang": dst, "words": words, "speakers": speakers, "cues": keep})
        lang3 = three_letter(dst)
        P.finish()
        return [((path, lang3, title_for(lang3, "translated"), False), None)]
    P.step("transcribe", "Transcribing…")
    tr = transcribe_clip(job, clip, caps.ffmpeg, model, req.get("mode") or "verbatim", lang, P.f)
    heard = [tuple(w) for w in tr["words"]]
    lang = lang or tr.get("language") or ""
    if script:
        cues, timed = read_script(script)
        if not lang:
            lang = guess_text_language(" ".join(c[2] for c in cues))
        words, owner = time_script(job, clip, caps, cues, lang, heard, P)
        keep = retime_cues(cues, [(w[1], w[2]) for w in words], owner) if timed else None
        meta = {"version": 1, "kind": "script", "source": clip.path, "script": script, "lang": lang,
                "words": words, "cues": keep, "keep_text": bool(timed)}
    else:
        if not heard:
            raise UserError("No speech was heard in {}.".format(clip.name))
        words = heard
        meta = {"version": 1, "kind": "speech", "source": clip.path, "lang": lang, "words": words,
                "model": model, "mode": req.get("mode") or "verbatim"}
    if req.get("speakers"):
        P.step("speakers", "Telling the speakers apart…")
        segments = speakers_of_clip(job, clip, caps.ffmpeg, int(req["speakers"]), P.f)
        meta["words"] = words = assign_speakers(words, segments)
        meta["speakers"] = True
    lang3 = three_letter(lang) if lang else UNKNOWN_LANGUAGE
    path = new_subtitle_path(clip.path, lang or "und")
    make_speech_subtitles(path, meta)
    replaces = req["source"] if kind == "retime" else None
    out.append(((path, lang3, title_for(lang3, "timed" if script else "transcribed") if not replaces else
                 req.get("title", ""), req.get("default", False)), replaces))
    dst = req.get("translate")
    if dst and dst != lang:
        # (the translation is added too, as the default subtitles; when it fails, the transcript still is)
        try:
            if not lang:
                raise UserError("The language spoken wasn't recognized, so the subtitles weren't translated: "
                                "pick it in the Subtitles tab, then use Translate in their ⋯ menu.")
            if not can_translate(registry or translate_registry(job), lang, dst):
                raise UserError("There is no translation from {} to {}: only the {} subtitles were made.".format(
                    short_language_name(lang), short_language_name(dst), short_language_name(lang)))
            P.step("translate", "Getting the translation…")
            setup_speech(job, ["translate"], None, [(lang, dst)], P.f)
            P.f(0.0, "Translating…")
            tw = translated_words(job, apply_fixes(words, st["fixes"]), lang, dst, P.f)
            tpath = new_subtitle_path(clip.path, dst)
            make_speech_subtitles(tpath, {"version": 1, "kind": "translation", "source": clip.path, "from": lang,
                                          "lang": dst, "words": tw, "speakers": bool(meta.get("speakers")),
                                          "cues": meta.get("cues")})
        except UserError as e:
            e.made = out
            raise
        t3 = three_letter(dst)
        out.append(((tpath, t3, title_for(t3, "translated"), True), None))
    P.finish()
    return out


# ----- the speech worker: runs in the speech environment (torch, transformers, numpy, sherpa-onnx)

SPEECH_RATE = 16000  # the models hear 16 kHz mono
SPEECH_WINDOW = 300.0  # seconds transcribed at a time (the model splits them into its own 35 s pieces)


def speech_worker():
    """ --speech-worker: does one task (JSON on stdin: 'task' transcribe | speakers | align | translate),
    writes what it made (JSON) to the file 'out', and prints "p <fraction> [what]" as it goes; failing,
    "e <why>", with the details on stderr """
    die_with_parent()

    def progress(f, text=None):
        try:
            print("p", "{:.4f}".format(max(0.0, min(1.0, f))) + (" " + text if text else ""), flush=True)
        except (BrokenPipeError, OSError):  # (the app is gone: so is what this was for)
            os._exit(1)
    try:
        spec = json.load(sys.stdin)
        task = {"transcribe": _w_transcribe, "speakers": _w_speakers, "align": _w_align,
                "translate": _w_translate}[spec["task"]]
        result = _w_run(task, spec, progress)
        write_json(spec["out"], result)
        progress(1.0)
        return 0
    except (BrokenPipeError, KeyboardInterrupt):
        pass
    except Exception as e:
        try:
            print("e", " ".join(str(e).split()) or type(e).__name__, flush=True)
        except (BrokenPipeError, OSError):
            pass
        sys.stderr.write(traceback.format_exc())
    return 1


def _w_audio(spec, start=None, length=None):
    """ the sound of the file, 16 kHz mono float32, as an ffmpeg process to read from """
    cmd = [spec["ffmpeg"], "-nostdin", "-v", "error"]
    if start:
        cmd += ["-ss", "{:.3f}".format(start)]
    if length:
        cmd += ["-t", "{:.3f}".format(length)]
    cmd += ["-i", spec["path"]]
    if spec.get("stream") is not None:
        cmd += ["-map", "0:{}".format(spec["stream"])]
    # (from the start of the video's timeline: where the sound starts later than the picture, as it can, by seconds
    # even, that is silence, else every time heard would be early by that much; and a gap in it is silence too)
    cmd += ["-vn", "-af", "aresample=async=1:first_pts=0", "-ac", "1", "-ar", str(SPEECH_RATE), "-f", "f32le", "-"]
    return subprocess.Popen(cmd, stdout=subprocess.PIPE, stdin=subprocess.DEVNULL)


def _w_read_all(spec, start=None, length=None):
    import numpy as np
    p = _w_audio(spec, start, length)
    data = p.stdout.read()
    p.wait()
    if p.returncode != 0:
        raise RuntimeError("ffmpeg couldn't read the sound")
    return np.frombuffer(data[:len(data) // 4 * 4], dtype=np.float32)


def _w_quiet_cut(np, audio, lo, hi):
    """ the quietest place (a sample index) between lo and hi, to cut the sound at between two words """
    frame = SPEECH_RATE // 20
    seg = audio[lo:hi]
    n = len(seg) // frame
    if n < 2:
        return hi
    energy = (seg[:n * frame].reshape(n, frame) ** 2).mean(1)
    k = int(np.argmin(np.convolve(energy, np.ones(5) / 5, mode="same")))
    return lo + k * frame + frame // 2


# video memory the speech model needs beyond its weights
# for SPEECH_WINDOW of sound at once (transcribing), for a piece of a script (aligning: at most 30 s), and for
# Whisper's pieces (30 s; 4 at once only when there is room for them: WHISPER_BATCH_ROOM)
SPEECH_GPU_ROOM = {"transcribe": 2 * 2**30, "align": 2**30, "whisper": 768 * 2**20}
WHISPER_BATCH_ROOM = 2 * 2**30


def _w_device(torch, spec, progress, room):
    """ "cuda" when there is an NVIDIA card with enough free memory for the model (its weights, at half
    precision as they are stored, and room to work), else "cpu". Which, and why, is spec['device_note'] (shown
    under what is being done: _w_with_note). """
    if spec.get("device") == "cpu":  # (asked for: once more after the GPU ran out of memory, say)
        device, note = "cpu", spec.get("device_note") or "Using CPU"
    else:
        device, note = "cpu", "Using CPU (no NVIDIA GPU)"
    if spec.get("device") != "cpu" and torch.cuda.is_available():
        try:
            free, total = torch.cuda.mem_get_info()
        except Exception as e:  # (a driver that can't say: the card isn't used)
            sys.stderr.write("the graphics card's memory can't be read: {}\n".format(e))
            free = None
            note = "Using CPU (the GPU's free memory can't be read)"
        if free is not None:
            weights = sum(os.path.getsize(os.path.join(spec["model"], f)) for f in os.listdir(spec["model"])
                          if f.endswith(".safetensors"))
            need = int(weights * 1.1) + room
            if free < need:
                sys.stderr.write("not using the graphics card: {} of video memory free, {} needed\n".format(
                    fmt_bytes(free), fmt_bytes(need)))
                note = "Using CPU (for GPU {} is needed but only {} is available)".format(fmt_bytes(need),
                                                                                          fmt_bytes(free))
            else:
                device, note = "cuda", "Using GPU (reserving {})".format(fmt_bytes(need))
    spec["device_note"] = note
    progress(0.0, _w_with_note(spec, "Loading the speech model…"))
    return device


def _w_with_note(spec, text):
    """ a progress text with which device does it, and why (spec['device_note']), after a tab: the window shows
    it on a line of its own """
    return text + "\t" + spec["device_note"] if spec.get("device_note") else text


def _w_out_of_memory(e):
    """ whether the error is the graphics card running out of memory """
    return type(e).__name__ == "OutOfMemoryError" or "CUDA out of memory" in str(e)


def _w_run(task, spec, progress):
    """ do the task; when the graphics card runs out of memory part way (another program took some), do it
    again on the processor """
    failed = None
    try:
        return task(spec, progress)
    except Exception as e:
        if spec.get("device") == "cpu" or not _w_out_of_memory(e):
            raise
        failed = " ".join(str(e).split())[:300]
    # (outside the except: its traceback no longer holds the model, so its memory can be given back)
    sys.stderr.write("the graphics card ran out of memory ({}): again on the processor\n".format(failed))
    try:
        import gc
        gc.collect()
        import torch
        torch.cuda.empty_cache()
    except Exception:
        pass
    spec = dict(spec, device="cpu", device_note="Using CPU (the GPU ran out of memory)")
    progress(0.0, _w_with_note(spec, "Starting again…"))
    return task(spec, progress)


def _w_model(spec, progress, room):
    import torch
    from transformers import AutoModelForSpeechSeq2Seq, AutoProcessor
    torch.set_num_threads(int(spec.get("threads") or 1))
    device = _w_device(torch, spec, progress, room)
    if device == "cuda":
        dtype = torch.bfloat16 if torch.cuda.is_bf16_supported() else torch.float16
    else:
        dtype = torch.float32
    processor = AutoProcessor.from_pretrained(spec["model"])
    model = AutoModelForSpeechSeq2Seq.from_pretrained(spec["model"], dtype=dtype)
    model = model.to(device).eval()
    return torch, processor, model


def _w_words(chunks, offset, end):
    """ the aligned words of a piece of sound, timed from the file's start: [[text, start, end]]. Words that
    couldn't be aligned (they are at the end) share the time after the last aligned one. """
    words = [[c["text"], round(c["timestamp"][0] + offset, 3), round(c["timestamp"][1] + offset, 3)]
             for c in chunks.get("chunks") or [] if c.get("text")]
    lost = [w.get("text", "") if isinstance(w, dict) else str(w) for w in chunks.get("unaligned_words") or []]
    lost = [w for w in lost if w]
    if lost:
        lo = words[-1][2] if words else offset
        step = max(0.05, (end - lo) / len(lost))
        for k, text in enumerate(lost):
            words.append([text, round(lo + k * step, 3), round(lo + (k + 1) * step, 3)])
    return words


def _w_pieces(spec):
    """ the sound, SPEECH_WINDOW at a time, each cut at a quiet moment near its end: (piece, its start, s) """
    import numpy as np
    p = _w_audio(spec)
    window = int(SPEECH_WINDOW * SPEECH_RATE)
    carry = np.zeros(0, np.float32)
    offset = 0.0
    done = False
    try:
        while not done:
            data = p.stdout.read(window * 4)
            done = len(data) < window * 4
            audio = np.concatenate([carry, np.frombuffer(data[:len(data) // 4 * 4], np.float32)])
            if not done and len(audio) > 30 * SPEECH_RATE:
                cut = _w_quiet_cut(np, audio, len(audio) - 15 * SPEECH_RATE, len(audio))
            else:
                cut = len(audio)
            piece, carry = audio[:cut], audio[cut:]
            yield piece, offset
            offset += len(piece) / SPEECH_RATE
    finally:
        p.kill()
        p.wait()


def _w_is_whisper(model_dir):
    return (read_json(os.path.join(model_dir, "config.json")) or {}).get("model_type") == "whisper"


def _w_transcribe(spec, progress):
    """ the words said in the sound, with their times: {'words': [[text, start, end]], 'language'}. The sound
    is transcribed SPEECH_WINDOW at a time (_w_pieces). """
    if _w_is_whisper(spec["model"]):
        return _w_whisper(spec, progress)
    progress(0.0, "Loading the speech model…")
    torch, processor, model = _w_model(spec, progress, SPEECH_GPU_ROOM["transcribe"])
    duration = float(spec.get("duration") or 0)
    lang = spec.get("language") or None
    words, texts = [], []
    end = 0.0
    doing = _w_with_note(spec, "Transcribing…")
    for piece, offset in _w_pieces(spec):
        progress(offset / duration if duration else 0.0, doing)
        if len(piece) >= SPEECH_RATE // 10:
            inputs = processor.apply_transcription_request(piece, language=lang, transcript_mode=spec.get("mode")
                                                           or "verbatim")
            chunk_index = inputs["audio_chunk_index"]
            inputs = inputs.to(model.device, dtype=model.dtype)
            with torch.inference_mode():
                out = model.generate(**inputs, return_alignment_logits=True)
            text = processor.decode(out.sequences, skip_special_tokens=True, audio_chunk_index=chunk_index)[0]
            if text.strip():
                texts.append(text)
                heard = lang or guess_text_language(" ".join(texts)) or "en"
                aligned = processor.align_word_timestamps([text], out.alignment_logits, inputs["attention_mask"],
                                                          language=heard, audio_chunk_index=chunk_index)
                words += _w_words(aligned[0] if isinstance(aligned, list) else aligned, offset,
                                  offset + len(piece) / SPEECH_RATE)
        end = offset + len(piece) / SPEECH_RATE
        progress(end / duration if duration else 0.0, doing)
    return {"words": words, "language": lang or guess_text_language(" ".join(texts)), "duration": end}



WHISPER_SPOTS = 2  # the loudest 30 s pieces of the sound the language spoken is told from (when not given)
WHISPER_PIECE = 30.0  # seconds of sound Whisper hears at once
# how Whisper transcribes each piece: one guess at a time (transformers would keep 5 by default, half as fast).
# (Not its long-form transcription: with one guess, that wrote everything in lower case without punctuation.)
WHISPER_GENERATE = {"task": "transcribe", "num_beams": 1}
WHISPER_QUIET = 0.002  # a piece no louder than this (its loudest sample) is silence: not transcribed, as
# Whisper makes words up in silence


def _w_whisper_language(torch, processor, model, audio):
    """ the language spoken (Whisper's code for it: ISO 639-1 mostly), told from the loudest pieces of
    the sound """
    import numpy as np
    n = 30 * SPEECH_RATE
    pieces = [audio[i:i + n] for i in range(0, len(audio), n)]
    pieces = sorted(pieces, key=lambda a: -float(np.mean(a ** 2)))[:WHISPER_SPOTS]
    feats = processor.feature_extractor(pieces, sampling_rate=SPEECH_RATE, return_tensors="pt").input_features
    gc = model.generation_config
    codes, ids = zip(*gc.lang_to_id.items())
    with torch.inference_mode():
        start = torch.full((len(pieces), 1), gc.decoder_start_token_id, device=model.device, dtype=torch.long)
        logits = model(input_features=feats.to(model.device, dtype=model.dtype), decoder_input_ids=start,
                       use_cache=False).logits[:, -1, list(ids)]
        chance = logits.float().softmax(-1).sum(0)
    return codes[int(chance.argmax())].strip("<|>")


def _w_whisper_words(chunks, offset, end):
    """ Whisper's words (the pipeline's chunks), timed from the file's start: [[text, start, end]] """
    words = []
    for c in chunks:
        text = (c.get("text") or "").strip()
        if not text:
            continue
        s, e = c.get("timestamp") or (None, None)
        s = words[-1][2] - offset if s is None and words else (s or 0.0)
        e = s + 0.3 if e is None or e < s else e
        words.append([text, round(min(s + offset, end), 3), round(min(e + offset, end), 3)])
    return words


def _w_whisper_pieces(np, audio):
    """ the sound cut into pieces Whisper hears at once (at most WHISPER_PIECE), each at a quiet moment
    in its last 8 s: [(its start, in samples, piece)] """
    n = int(WHISPER_PIECE * SPEECH_RATE)
    out, at = [], 0
    while len(audio) - at > n:
        cut = _w_quiet_cut(np, audio, at + n - 8 * SPEECH_RATE, at + n)
        out.append((at, audio[at:cut]))
        at = cut
    if len(audio) - at >= SPEECH_RATE // 10:
        out.append((at, audio[at:]))
    return out


def _w_trim_silence(np, audio, words, start):
    """ Whisper's word times, moved off the silence either side: it gives a pause to the word next to it (the
    first word of a piece starts with the piece, a word after a pause starts in the pause), so each word's
    start is moved to where the sound gets loud, and its end back to where it was last loud (by 20 ms steps,
    leaving it at least 80 ms; a word with nothing loud in it stays as it is). audio: the piece the words were heard in, starting at `start` seconds. """
    frame = SPEECH_RATE // 50
    n = len(audio) // frame
    if n < 2 or not words:
        return words
    level = np.sqrt((audio[:n * frame].reshape(n, frame) ** 2).mean(1))
    loud = level > max(0.15 * float(np.percentile(level, 95)), 1e-4)
    out = []
    for text, s, e in words:
        a, b = int((s - start) * 50), int(math.ceil((e - start) * 50))
        a, b = max(0, min(a, n)), max(0, min(b, n))
        if not loud[a:b].any():  # (said quietly, or nothing to go by: as it was)
            out.append([text, s, e])
            continue
        while a < b - 4 and not loud[a]:
            a += 1
        while b > a + 4 and not loud[b - 1]:
            b -= 1
        out.append([text, round(max(s, start + a / 50), 3), round(min(e, start + b / 50), 3)])
    return out


def _w_whisper(spec, progress):
    """ _w_transcribe with OpenAI's Whisper: each piece of the sound (_w_whisper_pieces) transcribed, with the
    time of each word from where the decoder's attention looks """
    import numpy as np
    progress(0.0, "Loading the speech model…")
    torch, processor, model = _w_model(spec, progress, SPEECH_GPU_ROOM["whisper"])
    # (for those times generate asks every layer for its attention; the encoder's isn't needed, and kept it
    # would be some 6 GB for each 30 s)
    encoder = model.get_encoder()
    encode = encoder.forward
    encoder.forward = lambda *a, **kw: encode(*a, **dict(kw, output_attentions=False))
    from transformers import pipeline
    # (on the device _w_model put it on: given none, the pipeline would move it to the graphics card whenever
    # there is one, even without the memory for it, and again when it is run once more on the processor)
    asr = pipeline("automatic-speech-recognition", model=model, tokenizer=processor.tokenizer,
                   feature_extractor=processor.feature_extractor, device=model.device)
    batch = 1
    if model.device.type == "cuda":
        try:
            batch = 4 if torch.cuda.mem_get_info()[0] >= WHISPER_BATCH_ROOM else 1
        except Exception:
            pass
    duration = float(spec.get("duration") or 0)
    lang = spec.get("language") or None
    words = []
    end = 0.0
    doing = _w_with_note(spec, "Transcribing…")
    for window, offset in _w_pieces(spec):
        if lang is None and len(window) >= SPEECH_RATE // 10:
            progress(offset / duration if duration else 0.0, _w_with_note(spec, "Telling which language is spoken…"))
            lang = _w_whisper_language(torch, processor, model, window)
        pieces = [(at, p) for at, p in _w_whisper_pieces(np, window) if np.abs(p).max() > WHISPER_QUIET]
        for k in range(0, len(pieces), batch):
            group = pieces[k:k + batch]
            progress((offset + group[0][0] / SPEECH_RATE) / duration if duration else 0.0, doing)
            with torch.inference_mode():
                outs = asr([{"raw": p, "sampling_rate": SPEECH_RATE} for at, p in group], batch_size=batch,
                           return_timestamps="word", generate_kwargs=dict(WHISPER_GENERATE, language=lang))
            for (at, p), out in zip(group, outs):
                start = offset + at / SPEECH_RATE
                words += _w_trim_silence(np, p, _w_whisper_words(out.get("chunks") or [], start,
                                                                 start + len(p) / SPEECH_RATE), start)
            done = offset + (group[-1][0] + len(group[-1][1])) / SPEECH_RATE
            progress(done / duration if duration else 0.0, doing)
        end = offset + len(window) / SPEECH_RATE
        progress(end / duration if duration else 0.0, doing)
    return {"words": words, "language": lang or "", "duration": end}


def _w_speakers(spec, progress):
    """ who speaks when: {'segments': [[start, end, speaker]]} (speakers numbered from 0) """
    import sherpa_onnx
    progress(0.0, "Reading the sound…")
    audio = _w_read_all(spec)
    threads = int(spec.get("threads") or 1)
    count = int(spec.get("count") or -1)
    config = sherpa_onnx.OfflineSpeakerDiarizationConfig(
        segmentation=sherpa_onnx.OfflineSpeakerSegmentationModelConfig(
            pyannote=sherpa_onnx.OfflineSpeakerSegmentationPyannoteModelConfig(model=spec["segmentation"]),
            num_threads=threads),
        embedding=sherpa_onnx.SpeakerEmbeddingExtractorConfig(model=spec["voices"], num_threads=threads),
        clustering=sherpa_onnx.FastClusteringConfig(num_clusters=count if count > 0 else -1,
                                                    threshold=float(spec.get("threshold") or SPEAKER_THRESHOLD)),
        min_duration_on=0.3, min_duration_off=0.5)
    if not config.validate():
        raise RuntimeError("the speaker models can't be used")
    sd = sherpa_onnx.OfflineSpeakerDiarization(config)

    def cb(done, total):
        progress(done / max(1, total), "Telling the speakers apart…")
        return 0
    result = sd.process(audio, callback=cb).sort_by_start_time()
    return {"segments": [[round(r.start, 3), round(r.end, 3), int(r.speaker)] for r in result]}


def _w_align(spec, progress):
    """ the times of the words of known text in pieces of the sound (forced alignment): spec 'pieces':
    [[start, end, text]] -> {'pieces': [[[word, start, end]] or None]} """
    progress(0.0, "Loading the speech model…")
    torch, processor, model = _w_model(spec, progress, SPEECH_GPU_ROOM["align"])
    lang = spec.get("language") or "en"
    out = []
    pieces = spec["pieces"]
    for n, (start, end, text) in enumerate(pieces):
        try:
            audio = _w_read_all(spec, start, max(0.2, end - start))
            inputs = processor.apply_transcription_request(audio, language=lang)
            chunk_index = inputs["audio_chunk_index"]
            inputs = inputs.to(model.device, dtype=model.dtype)
            with torch.inference_mode():
                enc = model.model.encoder(inputs["input_features"], attention_mask=inputs["attention_mask"],
                                          output_hidden_states=True)
                logits = model.get_alignment_logits(enc, inputs["input_features"], inputs["attention_mask"])
            r = processor.align_word_timestamps(text, logits, inputs["attention_mask"], language=lang,
                                                audio_chunk_index=chunk_index)
            r = r[0] if isinstance(r, list) else r
            out.append(None if r.get("unaligned_words") else _w_words(r, start, end))
        except Exception as e:  # (that piece keeps the times it has; out of video memory: _w_run tries again)
            if _w_out_of_memory(e):
                raise
            sys.stderr.write("piece {} wasn't aligned: {}\n".format(n, e))
            out.append(None)
        progress((n + 1) / len(pieces), "Timing the script…")
    return {"pieces": out}


def _w_translate(spec, progress):
    """ texts translated, through each step's model in turn: {'texts': [...]} """
    texts = list(spec["texts"])
    steps = spec["steps"]
    for k, step in enumerate(steps):
        progress(k / len(steps), "Loading the translation model…")
        tr = MarianTranslator(step["model"], step["source"], step["target"], step.get("shortlist"))
        texts = tr.translate(texts, lambda f: progress((k + f) / len(steps), "Translating…"))
    return {"texts": texts}


class MarianTranslator:
    """ a Firefox Translations model (Mozilla's Marian models for Bergamot: a transformer encoder, and a
    decoder whose self-attention is a simple recurrent unit, SSRU), run in numpy. The model file
    (model.*.intgemm.alphas.bin) has its weights as 8-bit integers, each matrix with its scale; they are
    turned back into floats, and as Marian does, each product's input is first rounded to 8 bits with the
    scale the model has for it. Decoding is greedy (as Firefox's), each step choosing among the shortlist's
    words (those likely to translate the sentence's words, and the most common ones). """
    T_FLOAT32, T_INTGEMM8 = 0x404, 0x4101

    def __init__(self, model, source_vocab=None, target_vocab=None, shortlist=None):
        """ (without the vocabularies, it translates token numbers: _batch) """
        import numpy as np
        self.np = np
        self.W, self.qa, self.cfg = self._read(model)
        self.src_sp = self.trg_sp = None
        self.eos = 0  # ("</s>": Marian's vocabularies have it first)
        if source_vocab:
            import sentencepiece as spm
            self.src_sp = spm.SentencePieceProcessor(model_file=source_vocab)
            self.trg_sp = spm.SentencePieceProcessor(model_file=target_vocab)
            self.eos = self.src_sp.piece_to_id("</s>")
        self.shortlist = self._read_shortlist(shortlist) if shortlist and os.path.exists(shortlist) else None
        c = self.cfg
        if c.get("type") != "transformer" or c.get("transformer-decoder-autoreg") != "rnn" \
                or c.get("dec-cell") != "ssru" or c.get("transformer-postprocess", "dan") != "dan" \
                or c.get("transformer-preprocess", "") or c.get("transformer-postprocess-top", ""):
            raise RuntimeError("this kind of translation model isn't supported")
        self.d = int(c["dim-emb"])
        self.heads = int(c["transformer-heads"])
        self.enc_depth, self.dec_depth = int(c["enc-depth"]), int(c["dec-depth"])
        self.ffn_depth = int(c.get("transformer-ffn-depth") or 2)
        self.swish = c.get("transformer-ffn-activation", "relu") == "swish"
        W = self.W
        self.src_emb = W["Wemb"] if "Wemb" in W else W["encoder_Wemb"]
        self.trg_emb = W["Wemb"] if "Wemb" in W else W["decoder_Wemb"]
        self.out_W = np.ascontiguousarray(W["decoder_ff_logit_out_W"] if "decoder_ff_logit_out_W" in W
                                          else self.trg_emb.T)
        self.out_b = W.get("decoder_ff_logit_out_b", np.zeros((1, self.out_W.shape[1]), np.float32)).reshape(-1)
        self.out_qa = self.qa.get("decoder_ff_logit_out_W", self.qa.get("Wemb"))

    @staticmethod
    def _yaml(text):
        out, key = {}, None
        for line in text.splitlines():
            if not line.strip():
                continue
            if line.strip().startswith("- ") and key:
                if not isinstance(out.get(key), list):
                    out[key] = []
                out[key].append(line.strip()[2:].strip())
                continue
            k, _, v = line.partition(":")
            key, v = k.strip(), v.strip().strip("\"'")
            out[key] = {"true": True, "false": False}.get(v, v)
        return out

    def _read(self, path):
        import struct
        np = self.np
        with open(path, "rb") as f:
            b = f.read()
        version, n = struct.unpack_from("<QQ", b, 0)
        if version != 1:
            raise RuntimeError("not a Marian model")
        off = 16
        heads = [struct.unpack_from("<QQQQ", b, off + 32 * i) for i in range(n)]
        off += 32 * n
        names = []
        for name_len, t, shape_len, size in heads:
            names.append(b[off:off + name_len - 1].decode())
            off += name_len
        shapes = []
        for name_len, t, shape_len, size in heads:
            shapes.append(struct.unpack_from("<{}i".format(shape_len), b, off))
            off += 4 * shape_len
        pad, = struct.unpack_from("<Q", b, off)
        off += 8 + pad
        W, qa, cfg = {}, {}, {}
        for (name_len, t, shape_len, size), name, shape in zip(heads, names, shapes):
            data = memoryview(b)[off:off + size]
            off += size
            if name == "special:model.yml":
                cfg = self._yaml(bytes(data).decode("utf-8", "replace").rstrip("\0"))
            elif name.endswith("_QuantMultA"):
                if t == self.T_INTGEMM8:  # (one 8-bit number, then its scale)
                    qa[name[:-11]] = struct.unpack_from("<b", data, 0)[0] / struct.unpack_from("<f", data, 1)[0]
                else:
                    qa[name[:-11]] = struct.unpack_from("<f", data, 0)[0]
            elif t == self.T_FLOAT32:
                W[name] = np.frombuffer(data, np.float32).reshape(shape).copy()
            elif t == self.T_INTGEMM8:
                rows, cols = shape
                q = np.frombuffer(data[:rows * cols], np.int8)
                scale, = struct.unpack_from("<f", data, rows * cols)
                if "Wemb" in name:  # (kept as it is; the others are stored transposed)
                    W[name] = q.reshape(rows, cols).astype(np.float32) / scale
                else:
                    W[name] = np.ascontiguousarray(q.reshape(cols, rows).T).astype(np.float32) / scale
            elif not name.startswith("special:"):
                raise RuntimeError("{} is of a kind ({:#x}) that isn't supported".format(name, t))
        return W, qa, cfg

    def _read_shortlist(self, path):
        import struct
        np = self.np
        with open(path, "rb") as f:
            b = f.read()
        magic, check, first, best, n_off, n_lists = struct.unpack_from("<6Q", b, 0)
        if magic != 0xF11A48D5013417F5:
            return None
        return (int(first), np.frombuffer(b, np.uint64, n_off, 48).astype(np.int64),
                np.frombuffer(b, np.uint32, n_lists, 48 + 8 * n_off).astype(np.int64))

    def _allowed(self, ids):
        first, off, lists = self.shortlist
        keep = self.np.zeros(self.out_W.shape[1], bool)
        keep[:first] = True
        for w in set(ids):
            if w + 1 < len(off):
                keep[lists[off[w]:off[w + 1]]] = True
        return keep

    def _mm(self, x, name):
        np = self.np
        w = self.W[name]
        q = self.qa.get(name)
        if q:
            x = np.clip(np.rint(x * q), -127, 127) / q
        return (x.reshape(-1, x.shape[-1]) @ w).reshape(x.shape[:-1] + (w.shape[1],))

    def _ln(self, p, x):
        np = self.np
        m = x.mean(-1, keepdims=True)
        v = ((x - m) ** 2).mean(-1, keepdims=True)
        return (x - m) / np.sqrt(v + 1e-6) * self.W[p + "_ln_scale"] + self.W[p + "_ln_bias"]

    def _pos(self, n, start=0):
        np = self.np
        half = self.d // 2
        inc = np.log(10000.0) / (half - 1)
        p = np.arange(start, start + n, dtype=np.float32)[:, None] * np.exp(np.arange(half) * -inc)[None, :]
        return np.concatenate([np.sin(p), np.cos(p)], -1).astype(np.float32)

    def _heads(self, x):
        B, L, d = x.shape
        return x.reshape(B, L, self.heads, d // self.heads).transpose(0, 2, 1, 3)

    def _attend(self, p, x, k, v, mask):
        np = self.np
        B, L, d = x.shape
        q = self._heads(self._mm(x, p + "_Wq") + self.W[p + "_bq"])
        z = q @ k.transpose(0, 1, 3, 2) / np.sqrt(d // self.heads) + mask
        z = np.exp(z - z.max(-1, keepdims=True))
        z /= z.sum(-1, keepdims=True)
        o = (z @ v).transpose(0, 2, 1, 3).reshape(B, L, d)
        return self._mm(o, p + "_Wo") + self.W[p + "_bo"]

    def _kv(self, p, x):
        return (self._heads(self._mm(x, p + "_Wk") + self.W[p + "_bk"]),
                self._heads(self._mm(x, p + "_Wv") + self.W[p + "_bv"]))

    def _ffn(self, p, x):
        np = self.np
        for i in range(1, self.ffn_depth):
            x = self._mm(x, "{}_W{}".format(p, i)) + self.W["{}_b{}".format(p, i)]
            x = x / (1 + np.exp(-x)) if self.swish else np.maximum(x, 0)
        return self._mm(x, "{}_W{}".format(p, self.ffn_depth)) + self.W["{}_b{}".format(p, self.ffn_depth)]

    def _batch(self, batch):
        np = self.np
        B, L = len(batch), max(len(s) for s in batch)
        ids = np.full((B, L), self.eos, np.int64)
        for i, s in enumerate(batch):
            ids[i, :len(s)] = s
        lengths = np.array([len(s) for s in batch])
        x = self.src_emb[ids] * np.sqrt(self.d) + self._pos(L)[None]
        mask = np.where(np.arange(L)[None, :] < lengths[:, None], 0.0, -1e8).astype(np.float32)[:, None, None, :]
        for i in range(1, self.enc_depth + 1):
            p = "encoder_l{}".format(i)
            k, v = self._kv(p + "_self", x)
            x = self._ln(p + "_self_Wo", x + self._attend(p + "_self", x, k, v, mask))
            x = self._ln(p + "_ffn_ffn", x + self._ffn(p + "_ffn", x))
        kv = [self._kv("decoder_l{}_context".format(i), x) for i in range(1, self.dec_depth + 1)]
        cells = [np.zeros((B, 1, self.d), np.float32) for _ in range(self.dec_depth)]
        if self.shortlist is not None:
            allow = np.stack([self._allowed(s) for s in batch])
            cols = np.flatnonzero(allow.any(0))
            out_W, out_b, allow = np.ascontiguousarray(self.out_W[:, cols]), self.out_b[cols], allow[:, cols]
        else:
            cols, out_W, out_b, allow = None, self.out_W, self.out_b, None
        y_emb = np.zeros((B, 1, self.d), np.float32)
        out = [[] for _ in range(B)]
        done = np.zeros(B, bool)
        limit = lengths * 3 + 10
        for t in range(int(limit.max())):
            y = y_emb * np.sqrt(self.d) + self._pos(1, t)[None]
            for i in range(1, self.dec_depth + 1):
                p = "decoder_l{}".format(i)
                f = 1 / (1 + np.exp(-(self._mm(y, p + "_rnn_Wf") + self.W[p + "_rnn_bf"])))
                cells[i - 1] = f * cells[i - 1] + (1 - f) * self._mm(y, p + "_rnn_W")
                y = self._ln(p + "_rnn_ffn", np.maximum(cells[i - 1], 0) + y)
                y = self._ln(p + "_context_Wo", y + self._attend(p + "_context", y, kv[i - 1][0], kv[i - 1][1], mask))
                y = self._ln(p + "_ffn_ffn", y + self._ffn(p + "_ffn", y))
            h = y[:, 0]
            if self.out_qa:
                h = np.clip(np.rint(h * self.out_qa), -127, 127) / self.out_qa
            logits = h @ out_W + out_b
            if allow is not None:
                logits = np.where(allow, logits, -np.inf)
            best = logits.argmax(-1)
            nxt = cols[best] if cols is not None else best
            for b in range(B):
                if not done[b]:
                    if nxt[b] == self.eos or len(out[b]) >= limit[b]:
                        done[b] = True
                    else:
                        out[b].append(int(nxt[b]))
            if done.all():
                break
            y_emb = self.trg_emb[nxt][:, None, :]
        return out

    def translate(self, texts, on_progress=None, batch_size=24):
        """ the texts translated, in order (sentences of a length are translated together: it is faster) """
        result = [""] * len(texts)
        ids = [self.src_sp.encode(t.strip())[:400] + [self.eos] if t.strip() else None for t in texts]
        order = sorted((i for i, s in enumerate(ids) if s), key=lambda i: len(ids[i]))
        for n in range(0, len(order), batch_size):
            part = order[n:n + batch_size]
            for i, r in zip(part, self._batch([ids[i] for i in part])):
                result[i] = self.trg_sp.decode(r)
            if on_progress:
                on_progress(min(1.0, (n + len(part)) / max(1, len(order))))
        return result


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
trim, stabilization (or following an object) and mute. Opens a window; files
can also be added there.

  --split        open the first video in the Split tab, to split it at its cuts
                 (also when this script's name contains "split", e.g. a link
                 named "Split video")
  --check        print what the installed ffmpeg (and OpenCV) supports and exit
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
        elif a == "--track-worker":  # (internal: the process that tracks an object, run_track)
            sys.exit(track_worker())
        elif a == "--speech-worker":  # (internal: transcribes, translates… in the speech environment)
            sys.exit(speech_worker())
        elif a == "--tracker-info":  # (internal: which tracker it would use, Caps.check_tracker)
            print(tracker_info())
            sys.exit(0)
        elif a == "--check":
            caps = Caps()
            caps.check(Job())
            caps.check_tracker(Job())
            for enc in caps.hw_encoders():
                caps.hw[enc] = caps.test_encoder(enc, Job()) or True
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
.join-buttons > button { min-height: 0; min-width: 0; padding: 0 3px; }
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
/* Original / Stabilized: the chosen view in the accent colour. The theme only shades it darker, which
   reads as the unchosen one beside a paler, greyed-out (disabled) "Stabilized" */
.mode-switch > button.toggle:checked { background-color: @vc_accent; color: white; }
.mode-switch > button.toggle:checked:hover { background-color: shade(@vc_accent, 1.08); }
.mode-switch > button.toggle:checked:active { background-color: shade(@vc_accent, 0.92); }
"""


def colour_swatch(colour, tooltip=None, size=10):
    """ a small square of a colour """
    area = Gtk.DrawingArea(content_width=size, content_height=size, valign=Gtk.Align.CENTER, tooltip_text=tooltip)
    area.set_draw_func(lambda a, cr, w, h: (cr.set_source_rgba(*(lambda c: (c.red, c.green, c.blue, 1.0))(C(colour))),
                                            cr.rectangle(0, 0, w, h), cr.fill()))
    return area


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


def draw_hatch(snap, rect, color, spacing=7, width=2):
    """ diagonal stripes over rect: the sign for "cut off, not in the video" """
    x, y, w, h = rect.get_x(), rect.get_y(), rect.get_width(), rect.get_height()
    snap.push_clip(rect)
    snap.save()
    snap.translate(P(x + w / 2, y + h / 2))
    snap.rotate(45)
    reach = int(w + h)
    for k in range(-reach, reach, spacing):
        snap.append_color(C(color), R(k, -reach, width, 2 * reach))
    snap.restore()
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


class Quiet:
    """ held (`with self.updating:`) while code sets widgets to match the model, so the handlers that
    check it (`if self.updating: return`) don't take those changes for the user's. It nests, and is let
    go however the block ends. """
    def __init__(self):
        self.depth = 0

    def __enter__(self):
        self.depth += 1
        return self

    def __exit__(self, *exc):
        self.depth -= 1

    def __bool__(self):
        return self.depth > 0


def rgb_texture(w, h, data):
    return Gdk.MemoryTexture.new(w, h, Gdk.MemoryFormat.R8G8B8, GLib.Bytes.new(data), w * 3)


class FrameCache:
    """ pictures of frames (textures), the `limit` used last kept. With a name, it fetches them too: in a
    LatestOnly worker of that name, so a newer request replaces the one waiting (and, with
    cancel_superseded, stops the one under way). Lives on the main thread; only fetch_one runs in the
    worker. """

    def __init__(self, limit, name=None, cancel_superseded=False):
        self.limit = limit
        self.pictures = collections.OrderedDict()  # key -> texture, the one used last at the end
        self.worker = LatestOnly(name, cancel_superseded=cancel_superseded) if name else None
        self.wanted = None  # the keys of the newest request, while it is wanted
        self.closed = False

    def get(self, key):
        tex = self.pictures.get(key)
        if tex is not None:
            self.pictures.move_to_end(key)
        return tex

    def put(self, key, tex):
        self.pictures[key] = tex
        self.pictures.move_to_end(key)
        while len(self.pictures) > self.limit:
            self.pictures.popitem(last=False)
        return tex

    def request(self, items, fetch_one, on_ready):
        """ fetch the pictures of items [(key, what fetch_one needs to make it)] that aren't here yet, in
        that order. fetch_one(job, arg) runs in the worker and returns (w, h, rgb bytes); on_ready(key,
        texture) is called on the main thread as each comes. Asked for the same keys again, it carries on;
        a newer request makes it stop before the next picture. """
        keys = [k for k, _ in items]
        if keys == self.wanted:
            return
        self.wanted = keys
        todo = [(k, arg) for k, arg in items if k not in self.pictures]
        if not todo:
            return

        def task(job):
            for key, arg in todo:
                if self.wanted is not keys:  # (asked for something else meanwhile)
                    return
                try:
                    w, h, data = fetch_one(job, arg)
                except UserError:
                    continue
                idle(self._ready, key, w, h, data, on_ready)
        self.worker.request(task)

    def _ready(self, key, w, h, data, on_ready):
        if not self.closed:
            on_ready(key, self.put(key, rgb_texture(w, h, data)))

    def forget(self):
        """ what was asked for isn't wanted any more: the worker stops before its next picture """
        self.wanted = None

    def stop(self):
        """ for good: the work under way is stopped, and nothing more comes """
        self.closed = True
        self.wanted = None
        if self.worker is not None:
            self.worker.stop()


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


class TimeBox(Gtk.Box):
    """ a number box for a time in a video, or a length of time (`length`). It shows seconds, or a frame number
    (a number of frames) while Units.frames, and takes either typed: see time_from_text. − and + and the ↑ ↓
    keys move it a frame (with Shift, ten); a length shown in seconds moves by `step` instead. frames() gives
    (fps, the video's FrameTable or None), asked each time, so the box goes by the frames' times once they are
    known. on_change() is called when the value changes, as a SpinButton's value-changed; on_typing(value,
    text) while something is typed (value None: not understood), and on_typing(None, None) once it is done.
    (Not a SpinButton: from Python, its "input" signal can't hand back the value read.) """

    def __init__(self, lo, hi, value=None, on_change=None, frames=None, length=False, step=None, digits=2,
                 width=8, on_typing=None):
        super().__init__()
        self.add_css_class("linked")
        self.lo, self.hi = lo, hi
        self.value = min(max(lo, value if value is not None else lo), hi)
        self.on_change, self.on_typing = on_change, on_typing
        self.frames = frames or (lambda: (30.0, None))
        self.length, self.step_secs, self.digits = length, step, digits
        self.showing = False  # the text is being set, not typed
        self.typed = False    # the text was typed, and not yet taken
        self.entry = Gtk.Entry(width_chars=width)
        self.entry.connect("activate", lambda *_: self.commit())
        self.entry.connect("changed", lambda *_: self._changed())
        focus = Gtk.EventControllerFocus()
        focus.connect("leave", lambda *_: self.commit(leaving=True))
        self.entry.add_controller(focus)
        keys = Gtk.EventControllerKey()
        keys.set_propagation_phase(Gtk.PropagationPhase.CAPTURE)
        keys.connect("key-pressed", self._key)
        self.entry.add_controller(keys)
        self.append(self.entry)
        for icon, n, tip in (("list-remove-symbolic", -1, "Back a frame (↓)"),
                             ("list-add-symbolic", 1, "On a frame (↑)")):
            b = Gtk.Button(icon_name=icon, focus_on_click=False, tooltip_text=tip)
            b.connect("clicked", lambda *_, n=n: (self.commit(), self.step(n)))
            self.append(b)
        self._show_value()

    def get_value(self):
        return self.value

    def set_value(self, v):
        v = min(max(self.lo, v), self.hi)
        changed = v != self.value
        self.value, self.typed = v, False
        self._show_value()
        if changed and self.on_change:
            self.on_change()

    def set_range(self, lo, hi):
        self.lo, self.hi = lo, hi
        self.set_value(self.value)

    def refresh(self):
        """ show the value again: the units, or the frames' times, changed """
        if not self.typed:
            self._show_value()

    def step(self, n):
        fps, table = self.frames()
        fps = float(fps or 30)
        if not self.length:
            self.set_value(frame_start(frame_at(self.value, fps, table) + n, fps, table, end=self.hi))
        elif Units.frames or not self.step_secs:
            self.set_value((round(self.value * fps) + n) / fps)
        else:
            self.set_value(self.value + n * self.step_secs)

    def parse(self):
        """ the value the text typed gives, or None """
        fps, table = self.frames()
        v = time_from_text(self.entry.get_text(), fps, Units.frames, table, end=self.hi, current=self.value,
                           length=self.length)
        return None if v is None else min(max(self.lo, v), self.hi)

    def commit(self, leaving=False):
        """ take what was typed (Enter, or the focus leaving). Enter on what can't be read keeps it, marked,
        to be put right; leaving puts the value back. """
        if not self.typed:
            return
        v = self.parse()
        if v is None and not leaving:
            self.entry.add_css_class("error")
            return
        self.typed = False
        self.entry.remove_css_class("error")
        if self.on_typing:
            self.on_typing(None, None)
        if v is None:
            self._show_value()
        else:
            self.set_value(v)
            self._show_value()  # (as it is shown, though the value is the same: 1:05 becomes 65.00)

    def _show_value(self):
        fps, table = self.frames()
        self.showing = True
        self.entry.set_text(time_text(self.value, fps, Units.frames, table, self.length, self.digits))
        self.showing = False

    def _changed(self):
        if self.showing:
            return
        self.typed = True
        self.entry.remove_css_class("error")
        if self.on_typing:
            self.on_typing(self.parse(), self.entry.get_text())

    def _key(self, ctrl, keyval, keycode, state):
        n = 10 if state & Gdk.ModifierType.SHIFT_MASK else 1
        if keyval in (Gdk.KEY_Up, Gdk.KEY_KP_Up, Gdk.KEY_Down, Gdk.KEY_KP_Down):
            self.commit(leaving=True)
            self.step(n if keyval in (Gdk.KEY_Up, Gdk.KEY_KP_Up) else -n)
        elif keyval == Gdk.KEY_Escape and self.typed:
            self.typed = False
            self.entry.remove_css_class("error")
            self._show_value()
            if self.on_typing:
                self.on_typing(None, None)
        else:
            return False
        return True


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


def line_after_first_factory():
    """ a drop-down list's rows (DropDown.set_list_factory), with a line under the first: a quick pick above
    the full list """
    f = Gtk.SignalListItemFactory()

    def setup(_f, item):
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6)
        row = Gtk.Box(spacing=8)
        row.append(label("", hexpand=True))
        check = Gtk.Image.new_from_icon_name("object-select-symbolic")  # (the chosen one, as GTK's own list)
        row.append(check)
        box.append(row)
        box.append(Gtk.Separator(visible=False, margin_bottom=2))
        item.set_child(box)
        item.connect("notify::selected", lambda it, _p: check.set_opacity(1.0 if it.get_selected() else 0.0))

    def bind(_f, item):
        box = item.get_child()
        row = box.get_first_child()
        row.get_first_child().set_text(item.get_item().get_string())
        row.get_last_child().set_opacity(1.0 if item.get_selected() else 0.0)
        box.get_last_child().set_visible(item.get_position() == 0)
    f.connect("setup", setup)
    f.connect("bind", bind)
    return f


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


def pick_save_path(parent, title, name, start, cb):
    """ ask where to save a file (name: what it is called at first); cb(path), or cb(None) when cancelled """
    if hasattr(Gtk, "FileDialog"):
        dlg = Gtk.FileDialog(title=title, modal=True, initial_name=name)
        if start and os.path.isdir(start):
            dlg.set_initial_folder(Gio.File.new_for_path(start))

        def done(d, res):
            try:
                g = d.save_finish(res)
            except GLib.Error:
                g = None
            cb(g.get_path() if g is not None else None)
        dlg.save(parent, None, done)
    else:
        dlg = Gtk.FileChooserNative.new(title, parent, Gtk.FileChooserAction.SAVE, "Save", "Cancel")
        dlg.set_current_name(name)
        if start and os.path.isdir(start):
            try:
                dlg.set_current_folder(Gio.File.new_for_path(start))
            except GLib.Error:
                pass

        def response(d, r):
            g = d.get_file() if r == Gtk.ResponseType.ACCEPT else None
            pick_video.keep.discard(d)
            cb(g.get_path() if g is not None else None)
        dlg.connect("response", response)
        pick_video.keep.add(dlg)  # a native dialog must be kept alive while it is open
        dlg.show()


def pick_files(parent, title, kind, patterns, cb, start=None):
    """ ask for files of one kind (several at once); cb([paths]), cb([]) when cancelled """
    f = Gtk.FileFilter()
    f.set_name(kind)
    for p in patterns:
        f.add_pattern(p)

    def paths(files):
        got = (files.get_item(i) for i in range(files.get_n_items())) if files is not None else ()
        return [p for p in (g.get_path() for g in got) if p]  # (not a file on this computer: skipped)
    if hasattr(Gtk, "FileDialog"):
        dlg = Gtk.FileDialog(title=title, modal=True)
        filters = Gio.ListStore.new(Gtk.FileFilter)
        filters.append(f)
        dlg.set_filters(filters)
        if start:
            dlg.set_initial_folder(Gio.File.new_for_path(start))

        def done(d, res):
            try:
                files = d.open_multiple_finish(res)
            except GLib.Error:
                files = None
            cb(paths(files))
        dlg.open_multiple(parent, None, done)
    else:
        dlg = Gtk.FileChooserNative.new(title, parent, Gtk.FileChooserAction.OPEN, "Open", "Cancel")
        dlg.set_select_multiple(True)
        dlg.add_filter(f)
        if start:
            try:
                dlg.set_current_folder(Gio.File.new_for_path(start))
            except GLib.Error:
                pass

        def response(d, r):
            pick_video.keep.discard(d)
            cb(paths(d.get_files()) if r == Gtk.ResponseType.ACCEPT else [])
        dlg.connect("response", response)
        pick_video.keep.add(dlg)  # a native dialog must be kept alive while it is open
        dlg.show()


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

        def copy_details(b):
            # (PyGObject has no Gdk.Clipboard.set_text)
            win.get_clipboard().set_content(Gdk.ContentProvider.new_for_value(title + "\n" + text + "\n\n" + details))
            b.set_label("Copied")
        copy.connect("clicked", copy_details)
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


# ----- speech tools: their windows

def form_window(parent, title, width=480):
    """ a small window of settings: (window, the box its contents go in, the row its buttons go in);
    Escape closes it """
    win = Gtk.Window(title=title, modal=parent is not None, default_width=width, resizable=True)
    if parent is not None:
        win.set_transient_for(parent)
    outer = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=14, margin_top=18, margin_bottom=18,
                    margin_start=18, margin_end=18)
    body = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=10, vexpand=True)
    outer.append(body)
    row = Gtk.Box(spacing=8, halign=Gtk.Align.END)
    outer.append(row)
    win.set_child(outer)
    keys = Gtk.EventControllerKey()
    keys.connect("key-pressed", lambda c, kv, kc, st: (win.close(), True)[1] if kv == Gdk.KEY_Escape else False)
    win.add_controller(keys)
    return win, body, row


def form_button(row, text, cb, style=None):
    b = Gtk.Button(label=text)
    if style:
        b.add_css_class(style)
    b.connect("clicked", lambda *_: cb())
    row.append(b)
    return b


def heading(text):
    t = label(wrap=True)
    t.set_markup("<b>{}</b>".format(GLib.markup_escape_text(text)))
    return t


def lines_settings(lines, speakers=True):
    """ the widgets of the subtitle layout (DEFAULT_LINES): (a grid, a function giving the settings) """
    g = Gtk.Grid(column_spacing=8, row_spacing=6)
    chars = spin(16, 80, 1, value=lines["chars"], width=4)
    count = spin(1, 3, 1, value=lines["lines"], width=4)
    longest = spin(2, 12, 0.5, 1, value=lines["longest"], width=4)
    shortest = spin(0.3, 3, 0.1, 1, value=lines["shortest"], width=4)
    names = Gtk.CheckButton(label="Start each speaker's turn with their name", active=lines["speaker_names"],
                            visible=speakers, tooltip_text="\"Speaker 1: …\" (Word fixes can rename them: "
                                                           "Speaker 1 = Anna)")
    for n, (text, w, tip) in enumerate((
            ("Characters a line", chars, "The longest a line can be. Chinese, Japanese and Korean characters "
                                         "count two."),
            ("Lines at once", count, "How many lines a subtitle can have"),
            ("Longest on screen", longest, "Seconds: a subtitle longer than this is split"),
            ("Shortest on screen", shortest, "Seconds: a short subtitle stays up this long, unless the next "
                                             "one comes first"))):
        g.attach(label(text, tooltip_text=tip), 0, n, 1, 1)
        w.set_tooltip_text(tip)
        w.set_halign(Gtk.Align.START)
        g.attach(w, 1, n, 1, 1)
    g.attach(names, 0, 4, 2, 1)

    def get():
        return {"chars": int(chars.get_value()), "lines": int(count.get_value()),
                "longest": round(longest.get_value(), 1), "shortest": round(shortest.get_value(), 1),
                "speaker_names": names.get_active()}
    return g, get


def fixes_editor(fixes):
    """ the word fixes, one a line ("wrong = right"), in an expander: (widget, a function giving them) """
    exp = Gtk.Expander(label="Word fixes ({})".format(len(fixes)) if fixes else "Word fixes")
    box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=4)
    box.append(label("Words the speech tools get wrong, as they should be: one a line, \"wrong = right\" "
                     "(Jon = John). Made in every transcript and translation until the app closes.", css="hint", wrap=True,
                     max_width_chars=50))
    sw = Gtk.ScrolledWindow(min_content_height=90, max_content_height=200, propagate_natural_height=True)
    tv = Gtk.TextView(monospace=True, wrap_mode=Gtk.WrapMode.WORD_CHAR)
    tv.get_buffer().set_text(fixes_text(fixes))
    sw.set_child(tv)
    box.append(sw)
    exp.set_child(box)

    def get():
        b = tv.get_buffer()
        return parse_fixes(b.get_text(b.get_start_iter(), b.get_end_iter(), False))
    return exp, get


def downloads_note(downloads):
    """ what will be downloaded first, or "" """
    if not downloads:
        return ""
    return "First downloads {} to {}: {}.".format(
        fmt_bytes(sum(n for _, n in downloads)), short_dir(speech_dir()),
        "; ".join("{} ({})".format(what, fmt_bytes(n)) for what, n in downloads))


def speech_languages():
    """ the languages a speech model hears (and LANGUAGES names), by name """
    named = {two for name, t, b, two in LANGUAGES if two}
    return sorted(set(WHISPER_LANGS + SPEECH_LANGS) & named, key=short_language_name)


def model_note(key, lang):
    """ what to tell when the model picked doesn't hear the language picked, or "" """
    used = model_for_language(key, lang)
    if used == key:
        return ""
    return "{} doesn't hear {}: {} is used.".format(TRANSCRIBE_MODELS[key][1], short_language_name(lang),
                                                     TRANSCRIBE_MODELS[used][1])


def model_choices():
    return [("{}: {} ({}){}".format(name, what, fmt_bytes(TRANSCRIBE_MODEL_BYTES[k]),
                                    ", downloaded" if transcribe_model_ready(k) else ""), k)
            for k, (repo, name, what) in TRANSCRIBE_MODELS.items()]


def fetch_registry_then(widget, cb):
    """ read the list of translation models in the background (if there is none yet), then cb() on the main
    thread, unless widget is gone """
    if translate_registry() is not None:
        cb()
        return

    def work():
        translate_registry(Job())
        idle(lambda: widget.get_root() is not None and cb())
    threading.Thread(target=work, daemon=True, name="translate-registry").start()


def translate_target_names(src=None):
    """ [(name, ISO 639-1)] of the languages there are translations into, by name (from src, or from
    English when the source isn't known yet), or None while the list isn't known """
    registry = translate_registry()
    if registry is None:
        return None
    codes = translate_targets(registry, src) if src else translate_targets(registry)
    return sorted(((short_language_name(c), c) for c in codes), key=lambda x: x[0])


def transcribe_dialog(parent, clip, on_go):
    """ the Transcribe window: how to make subtitles of what is said in the clip; on_go(request) """
    st = speech_settings()
    win, body, row = form_window(parent, "Add Subtitles with AI")
    body.append(heading("Subtitles of what is said in {}".format(clip.name)))
    g = Gtk.Grid(column_spacing=10, row_spacing=8)
    body.append(g)
    # the words: heard, or a script's
    hear = Gtk.CheckButton(label="Recognize the speech", active=True)
    use = Gtk.CheckButton(label="Time a script to it:")
    use.set_group(hear)
    script = [None]
    script_btn = Gtk.Button(label="Choose…", tooltip_text="A .txt file of what is said (a paragraph or line a "
                                                          "subtitle), or .srt subtitles whose times are wrong")
    words_box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=4)
    words_box.append(hear)
    sbox = Gtk.Box(spacing=6)
    sbox.append(use)
    sbox.append(script_btn)
    words_box.append(sbox)
    g.attach(label("Words", valign=Gtk.Align.START), 0, 0, 1, 1)
    g.attach(words_box, 1, 0, 1, 1)

    def picked(paths):
        if paths:
            script[0] = paths[0]
            script_btn.set_label(os.path.basename(paths[0]))
            use.set_active(True)
        update()
    script_btn.connect("clicked", lambda *_: pick_files(win, "Script", "Scripts (.txt, .srt)",
                                                        ["*.txt", "*.TXT", "*.srt", "*.SRT", "*.Srt"], picked,
                                                        start=os.path.dirname(clip.path)))
    models = model_choices()
    keys = [k for _, k in models]
    model_dd = dropdown([t for t, _ in models], keys.index(st.get("model") if st.get("model") in keys
                                                         else DEFAULT_TRANSCRIBE_MODEL))
    g.attach(label("Model"), 0, 1, 1, 1)
    g.attach(model_dd, 1, 1, 1, 1)
    langs = [None] + speech_languages()
    lang_dd = dropdown(["Detect it"] + [short_language_name(c) for c in langs[1:]],
                       langs.index(st.get("language")) if st.get("language") in langs else 0)
    lang_dd.set_list_factory(line_after_first_factory())
    lang_dd.set_tooltip_text("The language spoken. Detected, it may be wrong in a short clip: pick it then. "
                             "Transcribe 2 hears {} of these; Whisper the others.".format(len(SPEECH_LANGS)))
    g.attach(label("Language"), 0, 2, 1, 1)
    g.attach(lang_dd, 1, 2, 1, 1)
    modes = ["verbatim", "clean"]
    mode_dd = dropdown(["Everything said (with “uh”, repeats…)", "Clean (without “uh”, repeats…)"],
                       modes.index(st.get("mode")) if st.get("mode") in modes else 0)
    mode_tip = "Whisper leaves out most “uh”s and repeats on its own."
    g.attach(label("Words kept"), 0, 3, 1, 1)
    g.attach(mode_dd, 1, 3, 1, 1)
    counts = [0, -1] + list(range(2, 9))
    spk_dd = dropdown(["One speaker", "Auto-detect speakers"] + ["{} speakers".format(n) for n in range(2, 9)],
                      1)  # (detected: how many speak is the video's, so the choice isn't kept)
    spk_dd.set_tooltip_text("Who speaks: each speaker's turn starts a new subtitle, with their name if you "
                            "like. Knowing how many speak helps.")
    g.attach(label("Speakers"), 0, 4, 1, 1)
    g.attach(spk_dd, 1, 4, 1, 1)
    targets = [None]
    tr_dd = dropdown(["Don't translate"])
    tr_dd.set_tooltip_text("Also make subtitles in another language (with Mozilla's Firefox Translations "
                           "models, on this computer)")
    g.attach(label("Translate to"), 0, 5, 1, 1)
    g.attach(tr_dd, 1, 5, 1, 1)

    def fill_targets():
        names = translate_target_names()
        if names is None:
            tr_dd.set_model(Gtk.StringList.new(["Don't translate", "(the list can't be read: offline?)"]))
            del targets[1:]
            return
        targets[1:] = [c for _, c in names]
        tr_dd.set_model(Gtk.StringList.new(["Don't translate"] + [n for n, _ in names]))
        tr_dd.set_list_factory(line_after_first_factory())
        tr_dd.set_selected(targets.index(st.get("translate")) if st.get("translate") in targets else 0)
        update()
    exp = Gtk.Expander(label="Lines")
    lines_grid, get_lines = lines_settings(st["lines"])
    lines_grid.set_margin_top(6)
    exp.set_child(lines_grid)
    body.append(exp)
    fixes_w, get_fixes = fixes_editor(st["fixes"])
    body.append(fixes_w)
    note = label("", css="hint", wrap=True, max_width_chars=60)
    body.append(note)
    form_button(row, "Cancel", win.close)
    go = form_button(row, "Transcribe", lambda: done(), "suggested-action")

    def request():
        sel = tr_dd.get_selected()
        lang = langs[lang_dd.get_selected()]
        return {"kind": "transcribe", "model": model_for_language(keys[model_dd.get_selected()], lang),
                "language": lang,
                "mode": modes[mode_dd.get_selected()], "speakers": counts[spk_dd.get_selected()],
                "translate": targets[sel] if sel < len(targets) else None,
                "script": script[0] if use.get_active() else None}

    def update(*_):
        req = request()
        parts = ["transcribe"] + (["speakers"] if req["speakers"] else []) + (["translate"] if req["translate"] else [])
        src = req["language"] or "en"
        downloads = speech_downloads(parts, req["model"], [(src, req["translate"])] if req["translate"] else [],
                                     translate_registry())
        text = " ".join(t for t in (model_note(keys[model_dd.get_selected()], req["language"]),
                                    downloads_note(downloads)) if t)
        note.set_text(text)
        note.set_visible(bool(text))
        whisper = req["model"] == WHISPER_MODEL
        mode_dd.set_sensitive(not whisper)
        mode_dd.set_tooltip_text(mode_tip if whisper else None)
        go.set_label("Download and Transcribe" if downloads else "Transcribe")
        go.set_sensitive(not use.get_active() or script[0] is not None)
    def lang_picked(*_):
        # (a language Transcribe 2 doesn't hear: Whisper)
        key = model_for_language(keys[model_dd.get_selected()], langs[lang_dd.get_selected()])
        if key != keys[model_dd.get_selected()]:
            model_dd.set_selected(keys.index(key))
    lang_dd.connect("notify::selected", lang_picked)
    lang_picked()
    for w in (model_dd, lang_dd, spk_dd, tr_dd):
        w.connect("notify::selected", update)
    use.connect("toggled", update)

    def done():
        req = request()
        save_speech_settings(lines=get_lines(), fixes=get_fixes(), model=keys[model_dd.get_selected()],
                             language=req["language"],
                             mode=req["mode"], translate=req["translate"])
        win.close()
        on_go(req)
    update()
    fetch_registry_then(tr_dd, fill_targets)
    win.present()
    return win


def subtitle_source_language(sub):
    """ the language (ISO 639-1) a subtitle file is in: as the speech tools made it, as it is marked, or told
    from its text; "" when it isn't known """
    path, lang, title, default = sub
    meta = subtitle_meta(path)
    src = (meta or {}).get("lang") or two_letter(lang)
    if not src:
        try:
            src = guess_text_language(" ".join(c[2] for c in read_srt(path)))
        except UserError:
            src = ""
    return src


def translate_dialog(parent, clip, subs, on_go, first=0):
    """ the Translate window: one of the clip's subtitle files (subs: [(path, lang, title, default)], from
    subs[first]; a From list when there are several) translated into another language, English unless they
    are in English """
    win, body, row = form_window(parent, "Translate")
    body.append(heading("Translate {}".format(os.path.basename(subs[0][0])) if len(subs) == 1
                        else "Add a translation of these subtitles"))
    g = Gtk.Grid(column_spacing=10, row_spacing=8)
    body.append(g)
    names = [(title or language_name(lang)) + (" (default)" if default else "") for path, lang, title, default in subs]
    from_dd = dropdown(names, first)
    if len(subs) > 1:
        g.attach(label("From"), 0, 0, 1, 1)
        g.attach(from_dd, 1, 0, 1, 1)
    targets = []
    dd = dropdown(["…"])
    g.attach(label("Translate to"), 0, 1, 1, 1)
    g.attach(dd, 1, 1, 1, 1)
    about = label("", wrap=True, css="hint", max_width_chars=50)
    body.append(about)
    keep = label("", css="hint", wrap=True, max_width_chars=50)
    body.append(keep)
    note = label("", css="hint", wrap=True, max_width_chars=60)
    body.append(note)
    form_button(row, "Cancel", win.close)
    go = form_button(row, "Translate", lambda: done(), "suggested-action")
    go.set_sensitive(False)
    st = speech_settings()
    src = [""]

    def source():
        return subs[from_dd.get_selected()]

    def fill(*_):
        """ the languages there are translations into from the file picked, English first picked """
        sub = source()
        src[0] = subtitle_source_language(sub)
        meta = subtitle_meta(sub[0])
        del targets[:]
        go.set_sensitive(False)
        keep.set_visible(bool(src[0]))
        note.set_visible(False)
        if not src[0]:
            about.set_text("Which language these subtitles are in isn't known. Pick it in the Subtitles tab first.")
            dd.set_model(Gtk.StringList.new(["…"]))
            return
        about.set_text("From {}, with Mozilla's Firefox Translations models, on this computer{}.".format(
            short_language_name(src[0]), "" if src[0] == "en" else " (through English)"))
        keep.set_text("The translation keeps these subtitles' times." if not meta or meta.get("cues") or
                      meta.get("edited") else "Its lines are laid out as for the transcript (Lay Out Lines…).")
        names = translate_target_names(src[0])
        if names is None:
            dd.set_model(Gtk.StringList.new(["(the list of translations can't be read: offline?)"]))
            return
        if not names:
            dd.set_model(Gtk.StringList.new(["(there are no translations from {})".format(
                short_language_name(src[0]))]))
            return
        targets[:] = [c for _, c in names]
        dd.set_model(Gtk.StringList.new([n for n, _ in names]))
        prefer = next((c for c in ("en", st.get("translate")) if c in targets), targets[0])
        dd.set_selected(targets.index(prefer))
        go.set_sensitive(True)
        update()

    def update(*_):
        if not targets:
            return
        dst = targets[dd.get_selected()]
        downloads = speech_downloads(["translate"], None, [(src[0], dst)], translate_registry())
        note.set_text(downloads_note(downloads))
        note.set_visible(bool(downloads))
        go.set_label("Download and Translate" if downloads else "Translate")
    dd.connect("notify::selected", update)
    from_dd.connect("notify::selected", fill)
    fetch_registry_then(dd, fill)

    def done():
        if not targets:
            return
        dst = targets[dd.get_selected()]
        save_speech_settings(translate=dst)
        win.close()
        path, lang, title, default = source()
        on_go({"kind": "translate", "source": path, "lang": lang, "to": dst})
    win.present()
    return win


def retime_dialog(parent, clip, sub, on_go):
    """ the Time to the Speech window: retime a subtitle file by what is said """
    path, lang, title, default = sub
    st = speech_settings()
    win, body, row = form_window(parent, "Time to the Speech")
    body.append(heading("Time {} to what is said".format(os.path.basename(path))))
    body.append(label("Each subtitle is moved to when its words are said, found by recognizing the speech. "
                      "Its text stays as it is. Use it for subtitles that are out of step, or timed for "
                      "another cut of the video.", wrap=True, css="hint", max_width_chars=50))
    two = two_letter(lang)
    if two not in speech_languages():
        body.append(label("{} isn't one of the languages the speech models hear: the subtitles are timed by "
                          "matching what they hear, which may not work.".format(language_name(lang))
                          if lang != UNKNOWN_LANGUAGE else
                          "Their language isn't known: the language spoken is detected.", wrap=True,
                          max_width_chars=50))
    g = Gtk.Grid(column_spacing=10, row_spacing=8)
    body.append(g)
    models = model_choices()
    keys = [k for _, k in models]
    pick = model_for_language(st.get("model") if st.get("model") in keys else DEFAULT_TRANSCRIBE_MODEL, two)
    model_dd = dropdown([t for t, _ in models], keys.index(pick))
    g.attach(label("Model"), 0, 0, 1, 1)
    g.attach(model_dd, 1, 0, 1, 1)
    note = label("", css="hint", wrap=True, max_width_chars=60)
    body.append(note)
    form_button(row, "Cancel", win.close)
    go = form_button(row, "Time Them", lambda: done(), "suggested-action")

    def update(*_):
        key = keys[model_dd.get_selected()]
        downloads = speech_downloads(["transcribe"], model_for_language(key, two))
        text = " ".join(t for t in (model_note(key, two), downloads_note(downloads)) if t)
        note.set_text(text)
        note.set_visible(bool(text))
        go.set_label("Download and Time Them" if downloads else "Time Them")
    model_dd.connect("notify::selected", update)

    def done():
        save_speech_settings(model=keys[model_dd.get_selected()])
        win.close()
        on_go({"kind": "retime", "source": path, "lang": lang, "title": title, "default": default,
               "model": keys[model_dd.get_selected()]})
    update()
    win.present()
    return win


def layout_dialog(parent, path, on_done):
    """ the Lay Out Lines window: lay a transcript's or translation's lines out again """
    meta = subtitle_meta(path)
    st = speech_settings()
    win, body, row = form_window(parent, "Lay Out Lines")
    body.append(heading("Lay out the lines of {}".format(os.path.basename(path))))
    if meta.get("cues"):
        body.append(label("These subtitles keep the times of those they were made from: only the word fixes "
                          "change them.", wrap=True, css="hint", max_width_chars=50))
    grid, get_lines = lines_settings(meta.get("lines") or st["lines"], speakers=bool(meta.get("speakers")))
    grid.set_visible(not meta.get("cues"))
    body.append(grid)
    fixes_w, get_fixes = fixes_editor(st["fixes"])
    body.append(fixes_w)
    if meta.get("edited"):
        body.append(label("The changes you made to its text (Edit Text…) will be lost.", wrap=True,
                          css="error-text", max_width_chars=50))
    form_button(row, "Cancel", win.close)

    def done():
        lines, fixes = get_lines(), get_fixes()
        save_speech_settings(lines=lines, fixes=fixes)
        try:
            make_speech_subtitles(path, meta, lines, fixes)
        except (UserError, OSError) as e:
            message_dialog(win, "The lines weren't laid out", str(e))
            return
        win.close()
        on_done()
    form_button(row, "Lay Out", done, "suggested-action")
    win.present()
    return win


class SubtitleTextWindow:
    """ the Edit Text window: a subtitle file as text (SubRip: number, times, lines), to change its words or
    times, with find and replace. Saved, a file the speech tools made is changed; any other is copied to the
    RAM folder of what is made first (its own file isn't changed): on_saved(the path saved to). With on_saved None, the View
    Subtitles window: the same, to read (and find in) only, opened at the subtitle at the playhead. """
    def __init__(self, parent, clip, path, on_saved, position=None):
        self.clip, self.path, self.on_saved, self.position = clip, path, on_saved, position
        editing = on_saved is not None
        win, body, row = form_window(parent, "{}: {}".format("Edit Text" if editing else "View Subtitles",
                                                             os.path.basename(path)), width=640)
        win.set_default_size(640, 640)
        self.win = win
        bar = Gtk.Box(spacing=6)
        self.find = Gtk.SearchEntry(placeholder_text="Find" if editing else "Find (Enter: the next one)",
                                    hexpand=True)
        bar.append(self.find)
        if editing:
            self.replace = Gtk.Entry(placeholder_text="Replace with", hexpand=True)
            bar.append(self.replace)
            rep = Gtk.Button(label="Replace All")
            rep.connect("clicked", lambda *_: self._replace_all())
            bar.append(rep)
        body.append(bar)
        if editing:
            self.remember = Gtk.CheckButton(label="Also fix it in transcripts made until the app closes (a word fix)")
            body.append(self.remember)
        sw = Gtk.ScrolledWindow(vexpand=True, hexpand=True)
        self.tv = Gtk.TextView(monospace=True, wrap_mode=Gtk.WrapMode.WORD_CHAR, left_margin=6, right_margin=6,
                               top_margin=6, bottom_margin=6, editable=editing)
        try:
            with open(path, "rb") as f:
                text = decode_text(f.read(SRT_MAX_BYTES))
        except OSError as e:
            text = ""
            message_dialog(parent, "Can't read the subtitles", "{}: {}.".format(os.path.basename(path), e.strerror or e))
        self.tv.get_buffer().set_text(text.replace("\r\n", "\n").replace("\r", "\n"))
        sw.set_child(self.tv)
        body.append(sw)
        self.find.connect("activate", lambda *_: self._find_next())
        self.status = label("", css="hint", hexpand=True, wrap=True)
        row.set_halign(Gtk.Align.FILL)
        row.append(self.status)
        if position is not None:
            form_button(row, "Go to Playhead", self._go_to_playhead)
        if editing:
            form_button(row, "Cancel", win.close)
            form_button(row, "Save", self._save, "suggested-action")
        else:
            form_button(row, "Close", win.close, "suggested-action")
        win.present()
        if not editing and position is not None:
            GLib.idle_add(lambda: (self._go_to_playhead(), False)[1])

    def _text(self):
        b = self.tv.get_buffer()
        return b.get_text(b.get_start_iter(), b.get_end_iter(), False)

    def _find_next(self):
        needle = self.find.get_text()
        if not needle:
            return
        b = self.tv.get_buffer()
        start = b.get_iter_at_mark(b.get_insert())
        found = start.forward_search(needle, Gtk.TextSearchFlags.CASE_INSENSITIVE, None) or \
            b.get_start_iter().forward_search(needle, Gtk.TextSearchFlags.CASE_INSENSITIVE, None)
        if found:
            b.select_range(found[1], found[0])
            self.tv.scroll_to_iter(found[0], 0.2, False, 0, 0)

    def _replace_all(self):
        wrong, right = self.find.get_text(), self.replace.get_text()
        if not wrong:
            return
        text = self._text()
        pattern = re.compile(r"(?<!\w){}(?!\w)".format(re.escape(wrong)) if re.match(r"\w", wrong)
                             else re.escape(wrong), re.IGNORECASE)
        # (only in the subtitles' text, not in their numbers and times)
        lines, n = [], 0
        for line in text.split("\n"):
            if _SRT_TIMING.match(line) or line.strip().isdigit():
                lines.append(line)
            else:
                line, k = pattern.subn(right, line)
                lines.append(line)
                n += k
        self.tv.get_buffer().set_text("\n".join(lines))
        self.status.set_text("{} replaced.".format(n) if n else "“{}” isn't in it.".format(wrong))
        if n and self.remember.get_active():
            st = speech_settings()
            fixes = [f for f in st["fixes"] if f[0].lower() != wrong.lower()] + [(wrong, right)]
            save_speech_settings(fixes=fixes)

    def _go_to_playhead(self):
        t = self.position()
        b = self.tv.get_buffer()
        text = self._text()
        best, offset = None, 0
        for line in text.split("\n"):
            m = _SRT_TIMING.match(line)
            if m:
                g = m.groups()
                s = _srt_secs(*g[:4])
                if s <= t + 0.001:
                    best = offset
            offset += len(line) + 1
        if best is not None:
            it = b.get_iter_at_offset(best)
            b.place_cursor(it)
            self.tv.scroll_to_iter(it, 0.1, True, 0, 0.3)
            self.tv.grab_focus()

    def _save(self):
        cues = parse_srt(self._text())
        if not cues:
            self.status.set_text("There are no subtitles in it: each needs its times "
                                 "(00:00:01,000 --> 00:00:02,500) and its text.")
            self.status.add_css_class("error-text")
            return
        path = self.path
        if not is_made_subtitles(path):
            path = new_subtitle_path(self.clip.path, "edited")
        try:
            write_srt(path, cues)
            mark_subtitles_edited(path)
        except OSError as e:
            self.status.set_text("It couldn't be saved: {}.".format(e.strerror or e))
            self.status.add_css_class("error-text")
            return
        self.win.close()
        self.on_saved(path)


class SubtitlesSideBySide:
    """ the View Side by Side window: all of a clip's subtitle files at once, a column each, a row for each
    time a line starts. The lines that start together (a translation's and its original's) are on one row, so
    they scroll together. Find looks in every column; double-click a row (or Enter): the playhead goes there. """
    def __init__(self, parent, clip, position, seek):
        self.position, self.seek = position, seek
        lists, titles, problems = [], [], []
        for path, lang, title, default in clip.subtitles:
            try:
                lists.append(read_srt(path))
            except UserError as e:
                lists.append([])
                problems.append(str(e))
            titles.append((title or language_name(lang)) + (" (default)" if default else ""))
        for j, t in enumerate(titles):  # (two of the same language: their files tell them apart)
            if titles.count(t) > 1:
                titles[j] = "{}: {}".format(t, os.path.basename(clip.subtitles[j][0]))
        anchor = next((j for j, sub in enumerate(clip.subtitles) if sub[3]), 0)  # (the default's lines)
        self.rows = align_cues(lists, anchor)
        self.starts = [r[0] for r in self.rows]
        win, body, row = form_window(parent, "Subtitles Side by Side: {}".format(clip.name),
                                     width=min(1400, 220 + 380 * len(titles)))
        win.set_default_size(min(1400, 220 + 380 * len(titles)), 700)
        self.win = win
        self.find = Gtk.SearchEntry(placeholder_text="Find in any of them (Enter: the next one)", hexpand=True)
        self.find.connect("activate", lambda *_: self._find_next())
        body.append(self.find)
        self.sel = Gtk.SingleSelection(model=Gtk.StringList.new([str(i) for i in range(len(self.rows))]),
                                       autoselect=False, can_unselect=True)
        self.cv = Gtk.ColumnView(model=self.sel, show_row_separators=True, show_column_separators=True)
        self.cv.connect("activate", lambda cv, pos: self.seek(self.rows[pos][0]))
        self._column("Time", lambda r: GLib.markup_escape_text(fmt_time(r[0])), False)
        for j, t in enumerate(titles):
            self._column(t, lambda r, j=j: self._markup(r[1][j]), True)
        sw = Gtk.ScrolledWindow(vexpand=True, hexpand=True)
        sw.set_child(self.cv)
        body.append(sw)
        self.status = label("; ".join(problems) if problems else
                            "Double-click a line to move the playhead there.", css="hint", hexpand=True, wrap=True)
        row.set_halign(Gtk.Align.FILL)
        row.append(self.status)
        form_button(row, "Go to Playhead", self._go_to_playhead)
        form_button(row, "Close", win.close, "suggested-action")
        win.present()
        GLib.idle_add(lambda: (self._go_to_playhead(), False)[1])

    def _column(self, title, markup_of, expand):
        f = Gtk.SignalListItemFactory()
        f.connect("setup", lambda f, item: item.set_child(
            label("", wrap=True, yalign=0.0, wrap_mode=Pango.WrapMode.WORD_CHAR, width_chars=8 if not expand else 16,
                  max_width_chars=60, margin_top=2, margin_bottom=2, margin_start=4, margin_end=4)))
        f.connect("bind", lambda f, item: item.get_child().set_markup(
            markup_of(self.rows[int(item.get_item().get_string())])))
        self.cv.append_column(Gtk.ColumnViewColumn(title=title, factory=f, expand=expand, resizable=True))

    @staticmethod
    def _markup(text):
        if text is None:
            return ""
        markup = subtitle_markup(text)
        try:
            Pango.parse_markup(markup, -1, "\0")
            return markup
        except GLib.Error:  # (tags that don't pair up: the text without them)
            return GLib.markup_escape_text(re.sub(r"<[^>]*>|\{\\[^}]*\}", "", text))

    def _show_row(self, k):
        if hasattr(self.cv, "scroll_to"):  # (GTK 4.12)
            self.cv.scroll_to(k, None, Gtk.ListScrollFlags.SELECT | Gtk.ListScrollFlags.FOCUS, None)
        else:
            self.sel.set_selected(k)

    def _go_to_playhead(self):
        k = bisect.bisect_right(self.starts, self.position() + 0.001) - 1
        if self.rows:
            self._show_row(max(k, 0))

    def _find_next(self):
        needle = self.find.get_text().lower()
        if not needle or not self.rows:
            return
        n = len(self.rows)
        at = self.sel.get_selected()
        at = -1 if at == Gtk.INVALID_LIST_POSITION else at
        for d in range(1, n + 1):
            k = (at + d) % n
            if any(t is not None and needle in t.lower() for t in self.rows[k][1]):
                self._show_row(k)
                self.status.set_text("")
                return
        self.status.set_text("“{}” isn't in them.".format(self.find.get_text()))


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
        self.shown_any = False  # a picture has been shown (a texture or a playing video)
        self.texture = None
        self.blank = False   # the still is of another time than the playhead's: a checkerboard instead
        self.paintable = None
        self.paintable_orient = (0, False)  # textures arrive turned and mirrored; a playing video is done here
        self.paintable_natural = None  # (w, h) of the video before turning, in square pixels
        # how to move the picture shown, to show it stabilized: () -> None, or (dx, dy, degrees, scale): shifted
        # (a fraction of its width and height), then turned and zoomed about the middle of the frame; black
        # shows where moving it leaves the frame empty
        self.stab_at = None
        self.compare = False  # side by side: the picture as recorded at the left, stabilized at the right
        self.compare_caption = "Stabilized"  # what the one at the right is called
        # following an object: () -> None, or the box around it in the frame shown, (x0, y0, x1, y1, kind) in
        # source pixels, kind "mark" (marked by hand), "tracked", or "lost" (where it was last seen)
        self.track_at = None
        # subtitles: () -> the line to show over the picture now (SubRip text, with <i>, <b>, <u>), or None
        self.subtitle_at = None
        self._sub_layout = None  # (text, width, font size, the Pango layout)
        self.marking = False  # a drag draws a box around the object to follow (on_mark(x0, y0, x1, y1))
        self.on_mark = None
        self.mark_drag = None  # while drawing it: {"x0", "y0": where the press was (widget), "box": source px}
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
        self.shown_any = self.shown_any or texture is not None
        self.blank = False
        self.queue_draw()

    def set_blank(self, blank):
        """ hide the still (the crop stays), when it is known to be the wrong frame """
        if blank != self.blank:
            self.blank = blank
            self.queue_draw()

    def set_paintable(self, paintable):
        self._set_paintable(paintable)
        self.shown_any = self.shown_any or paintable is not None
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

    COMPARE_TOP = 28  # side by side: room above the pictures for what each is

    def _layout(self):
        """ (x, y, scale) of the picture in the widget, or None. Side by side, of the one at the right: the
        stabilized picture, with the crop on it (the one at the left is only to look at) """
        W, H = self.get_width(), self.get_height()
        if not self.src_w or W < 20 or H < 20:
            return None
        m = 12
        dw = self.src_w * self.sar
        if self.compare:
            top = self.COMPARE_TOP
            k = min((W - 3 * m) / (2 * dw), (H - m - top) / self.src_h)
            if k <= 0:
                return None
            return (W + m) / 2, top + (H - m - top - self.src_h * k) / 2, k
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
        if self.marking:
            self.set_cursor_from_name("crosshair")
            self.hover = None
        elif L and self.crop and self.editable and self.drag is None:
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
        if self.marking and L:
            sx, sy = self.to_src(x, y, L)
            self.mark_drag = {"x0": x, "y0": y, "box": (sx, sy, sx, sy)}
            return
        if not L or not self.crop or not self.editable:
            g.set_state(Gtk.EventSequenceState.DENIED)
            return
        h = self._hit(x, y, L)
        self.drag = {"handle": h, "x0": x, "y0": y, "start": self.crop}
        if h != "move":
            self.active = h

    def _drag_update(self, g, dx, dy):
        L = self._layout()
        if self.mark_drag is not None and L:
            m = self.mark_drag
            ax, ay = self.to_src(m["x0"], m["y0"], L)
            bx, by = self.to_src(m["x0"] + dx, m["y0"] + dy, L)
            m["box"] = (min(ax, bx), min(ay, by), max(ax, bx), max(ay, by))
            self.queue_draw()
            return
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
        if self.mark_drag is not None:
            x0, y0, x1, y1 = self.mark_drag["box"]
            self.mark_drag = None
            self.queue_draw()
            if abs(dx) >= 4 and abs(dy) >= 4 and x1 - x0 >= 2 and y1 - y0 >= 2 and self.on_mark:
                self.on_mark(x0, y0, x1, y1)  # (a click, or a line, marks nothing)
            return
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
        move = self.stab_at() if self.stab_at is not None and (self.paintable is not None or
                                                               (self.texture is not None and not self.blank)) else None
        if move is None:
            self._draw_frame(snap, rect, nearest)
            return
        dx, dy, deg, scale = move
        w, h = rect.get_width(), rect.get_height()
        cx, cy = rect.get_x() + w / 2, rect.get_y() + h / 2
        snap.push_clip(rect)
        snap.append_color(C("black"), rect)
        snap.save()
        snap.translate(P(cx, cy))
        snap.rotate(deg)
        snap.scale(scale, scale)
        snap.translate(P(dx * w - cx, dy * h - cy))
        self._draw_frame(snap, rect, nearest)
        snap.restore()
        snap.pop()

    def _draw_frame(self, snap, rect, nearest=False):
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
        elif self.texture is not None and not self.blank:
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
        if self.compare:  # as recorded at the left, whole (the crop is on the stabilized one)
            lx = ox - 12 - iw
            snap.push_clip(R(lx, oy, iw, ih))
            self._draw_frame(snap, R(lx, oy, iw, ih))
            snap.pop()
            for x, text in ((lx, "Original"), (ox, self.compare_caption)):
                self._text(snap, x + 4, oy - 22, text)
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
        self._draw_track(snap, L, R(ox, oy, iw, ih))
        if self.crop:
            self._draw_subtitle(snap, x0, y0, x1 - x0, y1 - y0)
        else:
            self._draw_subtitle(snap, ox, oy, iw, ih)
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

    # subtitles as mpv shows them by default: a sans-serif font 38 high, a black outline 3 wide, 22 above the
    # bottom, all of a picture 720 high (and in step with its height), centered, wrapped to its width
    SUB_FONT, SUB_BORDER, SUB_MARGIN = 38 / 720, 3 / 720, 22 / 720
    _SUB_RING = [(math.cos(a * math.pi / 8), math.sin(a * math.pi / 8)) for a in range(16)]

    def _draw_subtitle(self, snap, x, y, w, h):
        """ the line at the playhead (subtitle_at) over the picture kept (x, y, w, h in the widget) """
        text = self.subtitle_at() if self.subtitle_at is not None else None
        if not text or w < 40 or h < 40:
            return
        size = max(6.0, h * self.SUB_FONT)
        border, margin = max(1.0, h * self.SUB_BORDER), h * self.SUB_MARGIN
        width = int(w - 2 * max(margin, size / 2))
        key = (text, width, round(size, 1))
        if self._sub_layout is None or self._sub_layout[0] != key:
            layout = self.create_pango_layout(None)
            font = Pango.FontDescription.from_string("Sans")
            font.set_absolute_size(size * Pango.SCALE)
            layout.set_font_description(font)
            layout.set_width(max(1, width) * Pango.SCALE)
            layout.set_wrap(Pango.WrapMode.WORD_CHAR)
            layout.set_alignment(Pango.Alignment.CENTER)
            markup = subtitle_markup(text)
            try:
                Pango.parse_markup(markup, -1, "\0")
                layout.set_markup(markup, -1)
            except GLib.Error:  # (tags that don't pair up: the text without them)
                layout.set_text(re.sub(r"<[^>]*>|\{\\[^}]*\}", "", text), -1)
            self._sub_layout = (key, layout)
        layout = self._sub_layout[1]
        lw, lh = layout.get_pixel_size()
        # (a centered layout's lines are placed within its width)
        left, top = x + (w - width) / 2, y + h - margin - lh
        snap.push_clip(R(x, y, w, h))
        black, white = C("black"), C("white")
        for dx, dy in self._SUB_RING:
            snap.save()
            snap.translate(Graphene.Point().init(left + dx * border, top + dy * border))
            snap.append_layout(layout, black)
            snap.restore()
        snap.save()
        snap.translate(Graphene.Point().init(left, top))
        snap.append_layout(layout, white)
        snap.restore()
        snap.pop()

    TRACK_COLOURS = {"mark": "#ffd400", "tracked": "#57e389", "lost": "#ff6b6b"}

    def _draw_track(self, snap, L, rect):
        """ the box around the object followed (track_at), on the picture as it is drawn: moved with it when
        it is shown moved (_draw_image), and as it is on the one at the left side by side; and the box being
        drawn to mark it """
        if self.mark_drag is not None:
            x0, y0, x1, y1 = self.mark_drag["box"]
            (a, b), (c, d) = self.to_widget(x0, y0, L), self.to_widget(x1, y1, L)
            self._box(snap, a, b, c, d, "white")
            return
        got = self.track_at() if self.track_at is not None else None
        if not got:
            return
        x0, y0, x1, y1, kind = got
        colour = self.TRACK_COLOURS.get(kind, "white")
        pts = [self.to_widget(x, y, L) for x, y in ((x0, y0), (x1, y1))]
        if self.compare:  # as recorded, at the left: not moved
            shift = rect.get_width() + 12
            self._box(snap, pts[0][0] - shift, pts[0][1], pts[1][0] - shift, pts[1][1], colour, kind)
        move = self.stab_at() if self.stab_at is not None else None
        if move is not None:
            pts = [self._moved(x, y, rect, move) for x, y in ((pts[0][0], pts[0][1]), (pts[1][0], pts[0][1]),
                                                               (pts[0][0], pts[1][1]), (pts[1][0], pts[1][1]))]
            pts = [(min(p[0] for p in pts), min(p[1] for p in pts)), (max(p[0] for p in pts), max(p[1] for p in pts))]
        snap.push_clip(rect)
        self._box(snap, pts[0][0], pts[0][1], pts[1][0], pts[1][1], colour, kind)
        snap.pop()

    @staticmethod
    def _moved(x, y, rect, move):
        """ where the point (x, y) of the picture drawn in rect is once moved as _draw_image moves it """
        dx, dy, deg, scale = move
        w, h = rect.get_width(), rect.get_height()
        cx, cy = rect.get_x() + w / 2, rect.get_y() + h / 2
        px, py = x + dx * w - cx, y + dy * h - cy
        a = math.radians(deg)
        return (cx + scale * (px * math.cos(a) - py * math.sin(a)),
                cy + scale * (px * math.sin(a) + py * math.cos(a)))

    def _box(self, snap, x0, y0, x1, y1, colour, kind=None):
        """ a rectangle's outline, 2 px wide, outlined in black; "lost" is written beside a lost one """
        dark, light = C("rgba(0,0,0,0.75)"), C(colour)
        w, h = max(1.0, x1 - x0), max(1.0, y1 - y0)
        sides = ((x0, y0, w, 2), (x0, y0 + h - 2, w, 2), (x0, y0, 2, h), (x0 + w - 2, y0, 2, h))
        for rx, ry, rw, rh in sides:
            snap.append_color(dark, R(rx - 1, ry - 1, rw + 2, rh + 2))
        for rx, ry, rw, rh in sides:
            snap.append_color(light, R(rx, ry, rw, rh))
        if kind == "lost":
            self._text(snap, x0 + 2, y0 + h + 4, "lost here", bg="rgba(160,20,20,0.8)")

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

STRIP_COUNT = 24  # filmstrip frames over the whole clip, and again over the kept part when it is trimmed


class Timeline(Gtk.Widget):
    """ the clip's filmstrip with the kept part marked, and the scrubber: an outlined box to drag.
    Clicking elsewhere jumps there. While the pointer is over it, on_preview(t, x) is told the time
    and place it points at (or None, None when it leaves), for the enlarged frames either side; for a
    trim handle's frames it is also told handle="in" or "out".
    The start and end of the kept part are handles: a click selects one (until it is let go its frames
    are previewed while the pointer is over the timeline or after the arrow keys move it a frame,
    Shift: 10), a drag moves it; either way
    on_trim("in" or "out", t) is told where it should go. """
    HANDLE = 8  # how close (in px) to a start or end line a press must be to take hold of it
    SLOP = 6    # how far a press on a handle must move before it drags: a click only selects
    CUT = 30    # px: the band a part cut off an end is squeezed into
    GRAB = 2 * HANDLE + 12  # px: the narrowest the scrubber gets: on a handle it still has 6 px each side to grab
    ZOOM_MS = 250  # how long the timeline takes to zoom to a changed trim
    SUB_LANE = 5  # px: the height of a subtitle file's lane along its bottom (Subtitles tab)
    SUB_LANES = 4  # the most lanes shown

    def __init__(self, on_seek, on_preview, on_trim):
        super().__init__()
        self.set_hexpand(True)
        self.set_size_request(200, 56)
        self.set_focusable(True)
        self.on_seek, self.on_preview, self.on_trim = on_seek, on_preview, on_trim
        self.frame_step = None  # (t, n) -> the time n frames on from the one at t, when the frames' times are known
        self.fps = 30.0
        self.selected = None  # "in" or "out": the trim handle the arrow keys move
        self.selected_by = None  # "timeline", or "spin" while its number box has the focus
        self.keyed = False  # the arrow keys have moved the selected handle since the pointer left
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
        self.zoom = None  # while zooming to a changed trim: {"from": the _layout() then, "t0", "p": 0..1}
        self.zoom_tick = None
        self.marks = []  # split points to show on it: [(time, "auto" or "manual")]; or the marks of an object
                         # followed, "track"
        self.lost = []  # where the object followed was lost: [(start, end)], red along its bottom
        self.subs = []  # in the Subtitles tab: each subtitle file's (name, lines [(start, end, text)]), each in a
                        # lane of its colour (SUBTITLE_COLOURS) along its bottom
        self.followers = []  # widgets drawn on its scale (the Split tab's graph): redrawn with it
        self.connect("unmap", lambda *_: self._zoom_done(quiet=True))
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
        """ where times go: (a, b, ka, kb, m, W). The kept part a..b is spread over ka..kb, inset by half
        the box (m) from where it ends, so the box is always wholly inside the timeline and can be grabbed
        even at the start or end of the kept part. A part cut off an end is squeezed into a band of CUT px
        there (0..ka, kb..W), so trimming zooms in on what is kept. The box is one frame wide, or GRAB px
        if a frame is narrower than that. While a handle is dragged this stays as it was when the drag
        began, so the handle keeps up with the pointer; after a trim it moves to the new one over ZOOM_MS,
        so the zoom can be seen. """
        W = self.get_width()
        if self.frozen is not None and self.frozen[-1] == W:
            return self.frozen
        to = self._target_layout()
        z = self.zoom
        if z is None or z["from"][-1] != W:
            return to
        e = 1 - (1 - z["p"]) ** 3  # eased out
        return tuple(f + (t - f) * e for f, t in zip(z["from"][:-1], to[:-1])) + (W,)

    def _target_layout(self):
        """ _layout() for the trim as it is now, without zooming to it """
        W = self.get_width()
        a, b = self.trim_in, self._trim_t("out")
        band = min(self.CUT, W * 0.12)
        left = band if a > 0.001 else 0.0
        right = band if b < self.duration - 0.001 else 0.0
        # n frames over ka..kb, with half a box either side: a box of one frame is room / (n + 1)
        room = max(0.0, W - left - right)
        m = max(self.GRAB, room / (max(0.0, b - a) * self.fps + 1)) / 2
        return a, b, left + m, max(left + m + 1, W - right - m), m, W

    def _zoom_from(self, shown):
        """ move from the layout `shown` to the one for the trim now, over ZOOM_MS """
        if not self.get_mapped() or self.get_width() <= 0 or shown == self._target_layout():
            return
        self.zoom = {"from": shown, "t0": None, "p": 0.0}
        if self.zoom_tick is None:
            self.zoom_tick = self.add_tick_callback(self._zoom_step)
        self.queue_draw()

    def _zoom_step(self, widget, clock):
        z = self.zoom
        if z is None:
            self.zoom_tick = None
            return GLib.SOURCE_REMOVE
        now = clock.get_frame_time()
        if z["t0"] is None:
            z["t0"] = now
        z["p"] = min(1.0, (now - z["t0"]) / (self.ZOOM_MS * 1000.0))
        self.queue_draw()
        if z["p"] < 1.0:
            return GLib.SOURCE_CONTINUE
        self.zoom_tick = None
        self._zoom_done()
        return GLib.SOURCE_REMOVE

    def _zoom_done(self, quiet=False):
        if self.zoom_tick is not None:
            self.remove_tick_callback(self.zoom_tick)
            self.zoom_tick = None
        if self.zoom is not None:
            self.zoom = None
            if quiet:
                return
            self._update_cursor()
            self._update_preview()  # what is under the pointer (or where the handle is) has moved
            self.queue_draw()

    def _cut_bands(self):
        """ the bands the cut-off ends are squeezed into, from the end of the timeline to the kept part:
        [(x0, x1, seconds cut, "start" or "end")] """
        a, b, ka, kb, m, W = self._layout()
        bands = []
        if ka > m + 0.5:
            bands.append((0.0, ka, a, "start"))
        if W - kb > m + 0.5:
            bands.append((kb, W, self.duration - b, "end"))
        return bands

    def queue_draw(self):
        Gtk.Widget.queue_draw(self)
        for w in self.followers:
            w.queue_draw()

    def _x(self, t):
        return self._x_in(self._layout(), t)

    def _x_in(self, L, t):
        """ _x(t) for the layout L: to place many times at once """
        a, b, ka, kb, m, W = L
        if self.duration <= 0:
            return m
        if t < a:
            return ka * max(t, 0.0) / a if ka > m + 0.5 else ka
        if t > b:
            rest = self.duration - b
            return kb + (W - kb) * min(t - b, rest) / rest if W - kb > m + 0.5 else kb
        return ka + (t - a) / (b - a) * (kb - ka) if b > a else ka

    def _t(self, x):
        a, b, ka, kb, m, W = self._layout()
        if x < ka:
            return a * max(x, 0.0) / ka if ka > m + 0.5 else a
        if x > kb:
            return b + (self.duration - b) * min(x - kb, W - kb) / (W - kb) if W - kb > m + 0.5 else b
        return a + (x - ka) / max(1e-9, kb - ka) * (b - a)

    def box_half(self):
        return self._layout()[4]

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
        """ select a trim handle (None: none). While one is, the preview shows its frames (see
        _update_preview). """
        self.selected_by = by if which else None
        self.keyed = False
        if which != self.selected:
            self.selected = which
            self.queue_draw()
        self._update_preview()  # also when only `by` changed: that decides whether the preview shows

    def unselect(self, which, by):
        """ let go of the handle `by` selected, unless something else has selected one since """
        if which and self.selected == which and self.selected_by == by:
            self.select(None)

    def _update_preview(self):
        # a selected handle's frames show while it is dragged, the pointer is over the timeline, its number
        # box has the focus or the arrow keys have moved it since the pointer left; otherwise the preview
        # goes when the pointer leaves, so it isn't left covering the picture after a handle is clicked
        if self.selected and (self.hover_x is not None or self.handle_drag is not None
                              or self.selected_by == "spin" or self.keyed):
            self.on_preview(self._trim_t(self.selected), self._trim_x(self.selected), handle=self.selected)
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
        self.keyed = True  # show where it is now, even with the pointer elsewhere
        t = self._trim_t(self.selected)
        to = self.frame_step(t, frames) if self.frame_step else None
        self._move_handle(to if to is not None else t + frames / self.fps)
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
        shown, self.frozen = self.frozen, None  # now zoom in on the new kept part
        if shown is not None:
            self._zoom_from(shown)
        self._update_cursor()
        self._update_preview()
        self.queue_draw()

    def _sub_lane_at(self, y):
        """ the subtitle file whose lane is at height y, or None """
        lanes = self.subs[:self.SUB_LANES]
        top = self.get_height() - 2 - len(lanes) * self.SUB_LANE
        i = int((y - top) // self.SUB_LANE) if y >= top else -1
        return lanes[i] if 0 <= i < len(lanes) else None

    def _tooltip(self, widget, x, y, keyboard, tooltip):
        lane = self._sub_lane_at(y) if self.handle_drag is None else None
        if lane is not None:
            name, cues = lane
            t = self._t(x)
            line = next((text for s, e, text in cues if s <= t < e), None)
            tooltip.set_text(name + ("\n" + plain_subtitle(line) if line else ": nothing here"))
            return True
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
        self.keyed = False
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
        trimmed = any(k in kw and kw[k] != getattr(self, k) for k in ("trim_in", "trim_out"))
        # a new trim of the same clip zooms to it (unless a handle is being dragged: that waits for the end)
        shown = (self._layout() if trimmed and self.frozen is None and self.duration > 0
                 and kw.get("duration", self.duration) == self.duration else None)
        for k, v in kw.items():
            setattr(self, k, v)
        if shown is not None:
            self._zoom_from(shown)
        if trimmed and self.selected:
            self._update_preview()
        self.queue_draw()

    def do_snapshot(self, snap):
        W, H = self.get_width(), self.get_height()
        snap.append_color(C("#111"), R(0, 0, W, H))
        if self.duration <= 0:
            return
        a, b, ka, kb, _, _ = self._layout()
        # the filmstrip, over the part zoomed in on, from its start. A tile only shows a frame from its own
        # stretch of time; until one comes (a new trim zooms in on frames not made yet) it is a checkerboard,
        # not a frame from elsewhere that is known to be wrong. Zoomed in, only exact frames will do: the
        # quick ones of the whole clip are the keyframe before their time, which can be far off at that scale
        # (while zooming to a new trim they will do: it is over in a moment, and checkerboards would flicker)
        tile = max(8, H * self.aspect)
        zoomed = (a > 0.001 or b < self.duration - 0.001) and self.zoom is None
        frames = sorted((f for f in self.strip.values() if f[2] or not zoomed), key=lambda f: f[0])
        times = [f[0] for f in frames]
        per_tile = tile / max(1.0, kb - ka) * (b - a)
        tol = 0.5 * max(per_tile, (b - a) / STRIP_COUNT) + 0.002
        snap.push_clip(R(ka, 0, kb - ka, H))
        for i in range(int(math.ceil((kb - ka) / tile))):
            t = self._t(min(ka + (i + 0.5) * tile, kb))
            j = bisect.bisect_left(times, t)
            near = min((k for k in (j - 1, j) if 0 <= k < len(frames)), key=lambda k: abs(times[k] - t),
                       default=None)
            box = R(ka + i * tile, 0, tile, H)
            if near is not None and abs(times[near] - t) <= tol:
                snap.append_texture(frames[near][1], box)
            else:
                draw_checker(snap, box, tile=6)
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
        L = self._layout()
        for t0, t1 in self.lost:  # (in the Stabilize tab)
            if t1 > a and t0 < b:
                lx0, lx1 = self._x_in(L, max(t0, a)), self._x_in(L, min(t1, b))
                snap.append_color(C("#ff6b6b"), R(lx0, H - 6, max(2.0, lx1 - lx0), 4))
        self._draw_sub_lanes(snap, L, x_in, x_out, H)
        colours = {"manual": "#4fd1ff", "track": "#57e389"}
        for t, kind in self.marks:  # split points (in the Split tab), or the object's marks (Stabilize)
            if a <= t < b:
                mx = self._x_in(L, t)
                snap.append_color(C("rgba(0,0,0,0.7)"), R(mx - 1.5, 0, 3, H))
                snap.append_color(C(colours.get(kind, "#ffd400")), R(mx - 0.5, 0, 1, H))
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

    def _draw_sub_lanes(self, snap, L, x_in, x_out, H):
        """ each subtitle file's lines in the kept part: a bar for each in its lane, with a line where it starts
        (lines less than a pixel apart are drawn as one bar) """
        lanes = self.subs[:self.SUB_LANES]
        if not lanes or x_out <= x_in:
            return
        a, b = L[0], L[1]
        top = H - 2 - len(lanes) * self.SUB_LANE
        snap.append_color(C("rgba(0,0,0,0.8)"), R(x_in, top - 1, x_out - x_in, len(lanes) * self.SUB_LANE + 1))
        for i, (name, cues) in enumerate(lanes):
            colour = SUBTITLE_COLOURS[i % len(SUBTITLE_COLOURS)]
            fill, edge = C(colour + "c0"), C(colour)
            y, h = top + i * self.SUB_LANE, self.SUB_LANE - 1
            run, last_edge = None, -9.0
            for s, e, text in cues:
                if e <= a or s >= b:
                    continue
                x0, x1 = self._x_in(L, max(s, a)), self._x_in(L, min(e, b))
                if run is not None and x0 <= run[1] + 1:
                    run[1] = max(run[1], x1)
                else:
                    if run is not None:
                        snap.append_color(fill, R(run[0], y, max(1.0, run[1] - run[0]), h))
                    run = [x0, x1]
                if s >= a and x0 - last_edge >= 3:  # (its start, where there is room to see it)
                    snap.append_color(edge, R(x0, y, 1, h))
                    last_edge = x0
            if run is not None:
                snap.append_color(fill, R(run[0], y, max(1.0, run[1] - run[0]), h))

    def _draw_cut_band(self, snap, x0, x1, H, secs, end):
        """ a band standing for a part cut off the start or end: diagonal stripes, a zigzag where it meets
        the kept part (the timeline is broken there: its scale changes), and how long the cut part is """
        w = x1 - x0
        snap.append_color(C("#1a1a1a"), R(x0, 0, w, H))
        draw_hatch(snap, R(x0, 0, w, H), "rgba(255,255,255,0.13)")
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
    of frames from the 3 s before it and a strip from the 3 s after it (in Frames mode, the three frames
    right before it and the three right after). It lies over the bottom of the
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
        self.middle = None  # (texture, caption, cut out?)
        self.before = []    # (texture, cut out?) oldest first; texture False: past the start of the clip
        self.after = []     # likewise; False: past the end
        self.hatch = False  # stripe the frames that are cut out (not for a trim handle's frames)

    def show_at(self, x, aspect, middle, before, after, hatch=False):
        self.x, self.aspect, self.middle, self.before, self.after = x, aspect, middle, before, after
        self.hatch = hatch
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
    def _frame(snap, texture, x, y, w, h, cut=False, hatch=False):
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
        if hatch:  # and striped, like the timeline's cut-off bands
            s = max(8, int(min(w, h) / 12))
            draw_hatch(snap, R(x, y, w, h), "rgba(0,0,0,0.55)", spacing=s, width=s / 3)
            draw_hatch(snap, R(x, y, w, h), "rgba(255,255,255,0.35)", spacing=s, width=1)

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
            self._frame(snap, texture, xs, ys, ws, hs, cut, hatch=cut and self.hatch)
            xs += ws + self.GAP
        self._caption(snap, "\u2190 {:g} s before".format(self.SPAN), x0, ys, strip, above=True)

        xm = x0 + strip + self.SEP
        texture, caption, cut = self.middle
        self._frame(snap, texture, xm, ym, wm, hm, hatch=cut and self.hatch)  # large: striped, not dimmed
        for rx, ry, rw, rh in ((xm - 2, ym - 2, wm + 4, 2), (xm - 2, ym + hm, wm + 4, 2),
                               (xm - 2, ym, 2, hm), (xm + wm, ym, 2, hm)):
            snap.append_color(C("white"), R(rx, ry, rw, rh))
        self._caption(snap, caption, xm, ym + hm + 5, wm, above=False)

        xa = xm + wm + self.SEP
        xs = xa
        for texture, cut in self.after:
            self._frame(snap, texture, xs, ys, ws, hs, cut, hatch=cut and self.hatch)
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


class StillFrames:
    """ the sharp still frame of the editor's playhead while it isn't playing: taken by ffmpeg from the clip
    (or from its stabilized preview), only the newest one asked for. A picture of another time than the
    playhead's gives way to a checkerboard if the right one takes long, so a wrong frame is never shown
    for long. Used by ClipEditor (ed), whose view it draws in.
    Once the times of the video's frames are known (its FrameTable), frames are found by their number, so
    each is exactly the one shown at the playhead, and stepping goes from one frame to the next, however
    unevenly they are spaced. Then too, once a still has come, the frames around it are decoded (a run of
    them, in one go), so stepping a frame or two shows the next one at once; stepping on, the next run is
    fetched before it is needed. """

    NEAR = 9                 # frames in a run: the still's and those around it
    NEAR_BYTES = 128 << 20   # but no more pictures in one than this (a 4K one is 25 MB)
    RUNS = 3                 # runs kept: the one stepped through and those before it

    def __init__(self, ed):
        self.ed = ed
        self.worker = LatestOnly("frames-{}".format(ed.clip.id), cancel_superseded=True)
        self.gen = 0             # a still that was asked for before this changed is not wanted any more
        self.shown = None        # (source, time sought) of the still in the view, when it is one taken here
        self.shown_pos = None    # the playhead's time the picture in the view is of (None: not known)
        self.wanted_pos = None   # and the one the still on its way is of
        self.scrub_timer = None  # until the still of where the playhead was moved to is asked for
        self.blank_timer = None  # until the picture, now of the wrong time, gives way to a checkerboard
        self.runs = []           # frames in a row: {key, table, at, first, count, pictures, last, done, came}
        self.pending = None      # (gen, key, frame, time sought) of the still a run under way is to bring
        self.last = None         # (key, frame) of the still asked for last: which way stepping goes
        self.direction = 0       # 1 stepping on, -1 back, 0 neither
        self.closed = False

    def cancel(self):
        """ playing starts: a still on its way would take the video's place when it came """
        self.gen += 1
        self.pending = None
        if self.scrub_timer:
            GLib.source_remove(self.scrub_timer)
            self.scrub_timer = None
        if any(not r['done'] for r in self.runs):  # frames being decoded are wanted no more than the still
            self._abandon_runs()
            self.worker.request(lambda job: None)

    def forget(self):
        """ the still in the view was replaced (or may be): asked for its time again, it is fetched again """
        self.shown = None

    def showing(self, pos):
        """ another picture of the playhead's frame at pos is in the view (a played frame, a filmstrip one) """
        self.shown = None
        self.shown_pos = pos

    def is_current(self):
        """ is the picture in the view the frame at the playhead? """
        return self.shown_pos is not None and abs(self.shown_pos - self.ed.position) <= self._half_frame()

    def _half_frame(self):
        return 0.5 / float(self.ed.clip.fps or 30)

    def moved(self):
        """ the playhead moved while nothing plays: a frame already decoded (or a filmstrip picture of this
        very frame) is shown at once; otherwise the picture, now of another time, gives way to a checkerboard
        if the frame takes long (not at once: stepping a frame or two would flicker). The still follows once
        the playhead rests. """
        ed, c = self.ed, self.ed.clip
        if ed.view.paintable is None:
            where = self._where()
            k = self._frame_at(*where) if where is not None else None
            if k is not None and self._find(self._key(where[0]), k)[0] == "have":
                if self.scrub_timer:
                    GLib.source_remove(self.scrub_timer)
                    self.scrub_timer = None
                self.request()
                return
            current = self.is_current()
            exact = [f for f in c.strip.values() if f[2] and abs(f[0] - ed.position) <= self._half_frame()] \
                if not ed.preview_video() and not current else []
            if exact:
                ed.view.set_texture(exact[0][1])
                self.showing(ed.position)  # a small picture: the sharp frame is still to be fetched
            elif not current and self.blank_timer is None:
                self.blank_timer = GLib.timeout_add(150, self._blank_stale)
        if self.scrub_timer:
            GLib.source_remove(self.scrub_timer)
        self.scrub_timer = GLib.timeout_add(40, self._scrub_fire)

    def _scrub_fire(self):
        self.scrub_timer = None
        self.request()
        return False

    def _blank_stale(self):
        self.blank_timer = None
        if self.ed.view.paintable is None and not self.is_current():
            self.ed.view.set_blank(True)
        return False

    def source(self):
        """ (path, stream index, width, height, clip time at its start) to take still frames from """
        c = self.ed.clip
        if self.ed.preview_video():
            if c.proxy_state != 'ready':
                return None
            p = c.proxy  # made without the turn; it is turned as frames are taken from it
            w, h = rotated_size(p['width'], p['height'], c.rotate)
            return p['path'], 0, w, h, p['start']
        w, h = frame_size(c.vw, c.vh, MAX_FRAME_SIDE)
        return c.path, c.video_index, w, h, 0.0

    def _where(self):
        """ (source, time in it) of the playhead's still (the time None for a picture), or None when there
        is nothing to take it from """
        ed, c = self.ed, self.ed.clip
        src = self.source()
        if src is None or not ed.caps.ffmpeg:
            return None
        if c.is_image:
            return src, None
        if ed.preview_video():
            # the stabilized preview starts at the trim start; outside the kept part show its nearest end
            return src, min(max(ed.position - src[4], 0.0), max(0.0, c.effective_duration - 0.05))
        return src, ed.position

    def _key(self, src):
        """ what the pictures of a run depend on """
        return src, self.ed.clip.orient

    def table(self, src=None):
        """ the frame times of `src` (by default what stills are taken from now): None until they have been
        read, and for a picture or a video whose packets have no timestamps """
        src = src or self.source()
        if src is None or self.ed.clip.is_image:
            return None
        return frame_table(self.ed.caps, src[0], src[1], self._table_ready)

    def _table_ready(self, table):
        # the still in the view was found by its time: now it can be by its frame, and those around it come
        if not self.closed and table is not None and self.ed.view.paintable is None and not self.ed.player.busy:
            self.request()

    def _frame_at(self, src, t):
        """ the frame shown at time t of src (None: a picture, or the times of its frames aren't known) """
        table = self.table(src) if t is not None else None
        return None if table is None else min(table.at(t), len(table) - 1)

    def step_target(self, n):
        """ the time of the frame n frames on from the playhead's (back when n < 0), within the kept part;
        None while the times of the frames aren't known """
        ed, c = self.ed, self.ed.clip
        where = self._where()
        k = self._frame_at(*where) if where is not None else None
        if k is None:
            return None
        table, off = self.table(where[0]), where[0][4]
        first = table.at(c.trim_in - off)
        last = min(table.at(ed._out() - off), len(table)) - 1  # (a frame from the end of the kept part on isn't in it)
        if last < first:
            return None
        return table.times[min(max(k + n, first), last)] + off

    def request(self, force=False):
        """ the still of the playhead's frame, unless it is in the view already (or force) """
        ed, c = self.ed, self.ed.clip
        where = self._where()
        if where is None:
            return
        src, t = where
        path, index, w, h, offset = src
        key = self._key(src)
        k = self._frame_at(src, t)
        seek = t if k is None else self.table(src).seek_time(k)
        if not force and self.shown == (src, seek) and ed.view.paintable is None:
            # the still already shown (in Stabilized mode, the positions near an end share one): it is
            # the frame here, so it isn't blanked as stale
            self.wanted_pos = self.shown_pos = ed.position
            ed.view.set_blank(False)
            ed.update_outside_message()
            return
        self.gen += 1
        gen = self.gen
        self.wanted_pos = ed.position
        self.pending = None
        caps, orient = ed.caps, c.orient
        color = None if ed.preview_video() else c.color  # the stabilized preview is SDR
        run = None
        if k is not None:
            self._note_direction(key, k)
            kind, tex = self._find(key, k)
            if kind == "have":
                if not ed.player.busy:
                    self._show(src, seek, tex)
                self._fetch_near(key, k)
                return
            if kind == "coming":  # the run being decoded brings it
                self.pending = (gen, key, k, seek)
                return
            run = self._new_run(key, k)
        decode = self._decoder(run, caps, path, index, w, h, orient, color)

        def fetch(job):
            if gen == self.gen:
                try:
                    data = extract_rgb(caps, path, index, seek, w, h, job, orient=orient, color=color)
                    idle(self._ready, gen, src, seek, w, h, data, None)
                except UserError as e:
                    idle(self._ready, gen, src, seek, w, h, None, e)
            decode(job)  # then the frames around it
        self.worker.request(fetch)

    def _ready(self, gen, src, seek, w, h, data, err):
        # a still that was asked for before play was pressed must not take the playing video's place
        if gen != self.gen or self.ed.player.busy:
            return
        if err:
            self.ed.view.set_message("Couldn't show this frame: {}".format(err))
            return
        self._show(src, seek, rgb_texture(w, h, data))

    def _show(self, src, seek, tex):
        self.shown = (src, seek)
        self.shown_pos = self.wanted_pos
        self.ed.view.set_texture(tex)
        self.ed.update_outside_message()

    # ----- the frames around the still

    def _note_direction(self, key, k):
        """ a step of up to ten frames (Shift+arrow) from the still asked for last sets the direction """
        last, self.last = self.last, (key, k)
        if last is not None and last[0] == key and 0 < abs(k - last[1]) <= 10:
            self.direction = 1 if k > last[1] else -1
        else:
            self.direction = 0

    def _find(self, key, k):
        """ is frame k in a run? ("have", its picture); ("coming", None) while a run being decoded is to
        bring it; else (None, None) """
        for r in reversed(self.runs):
            if r['key'] != key:
                continue
            tex = r['pictures'].get(k)
            if tex is not None:
                return "have", tex
            if not r['done'] and r['last'] < k < r['first'] + r['count']:
                return "coming", None
        return None, None

    def _fetch_near(self, key, k):
        """ frame k was decoded: when the run it is in ends within two frames of it (the way stepping goes),
        fetch the next one """
        table = self.table(key[0])
        if table is None:
            return
        for d in ((self.direction,) if self.direction else (1, -1)):
            if 0 <= k + 2 * d < len(table) and self._find(key, k + 2 * d)[0] is None:
                ed, src = self.ed, key[0]
                run = self._new_run(key, k)
                color = None if ed.preview_video() else ed.clip.color
                self.worker.request(self._decoder(run, ed.caps, src[0], src[1], src[2], src[3], key[1], color))
                return

    def _abandon_runs(self):
        """ the worker is given new work: the run under way stops (what it decoded is kept), and one
        waiting to start never will """
        for r in self.runs:
            r['done'] = True

    def _new_run(self, key, k):
        """ a run of frames around frame k, more of them the way stepping goes; the worker is to decode it """
        self._abandon_runs()
        table = self.table(key[0])
        w, h = key[0][2], key[0][3]
        n = max(3, min(self.NEAR, self.NEAR_BYTES // (w * h * 3)))
        before = {1: 1, -1: n - 2}.get(self.direction, n // 2)
        first = max(0, k - before)
        run = {'key': key, 'table': table, 'at': k, 'first': first, 'count': min(n, len(table) - first),
               'pictures': {}, 'last': first - 1, 'done': False, 'came': None}
        self.runs.append(run)
        del self.runs[:-self.RUNS]
        return run

    def _decoder(self, run, caps, path, index, w, h, orient, color):
        """ the worker's part in decoding a run (None: nothing) """
        def decode(job):
            if run is None or run['done']:
                return
            came = None
            try:
                came = extract_run(caps, path, index, run['table'].seek_time(run['first']), run['count'], w, h,
                                   job, lambda ft, data: idle(self._run_frame, run, w, h, ft, data),
                                   orient=orient, color=color)
            except UserError as e:
                log("couldn't decode the frames around the still:", e)
            finally:
                idle(self._run_done, run, came)
        return decode

    def _run_frame(self, run, w, h, ft, data):
        if self.closed or not any(r is run for r in self.runs):
            return
        k = run['table'].frame_of(ft)
        if k is None or k <= run['last']:  # not a frame it knows (one ffmpeg made up?): not to be trusted
            return
        run['last'] = k
        tex = run['pictures'][k] = rgb_texture(w, h, data)
        p = self.pending
        if p is not None and p[1] == run['key'] and p[2] == k:
            self.pending = None
            if p[0] == self.gen and not self.ed.player.busy:
                self._show(p[1][0], p[3], tex)
                self._fetch_near(p[1], k)

    def _run_done(self, run, came):
        if self.closed:
            return
        if not run['done'] or came is not None:
            run['came'] = came
        run['done'] = True
        p = self.pending
        if p is not None and p[0] == self.gen and self._find(p[1], p[2])[0] != "coming":
            self.pending = None  # it didn't bring the still waited for: fetch it on its own
            self.request(force=True)
        elif p is None and came and self.last is not None and self.runs and self.runs[-1] is run \
                and run['at'] != self.last[1] and self.is_current() and not self.ed.player.busy:
            # it was the frames the still came in, not ones fetched for it: are more wanted now?
            self._fetch_near(*self.last)

    def stop(self):
        self.closed = True
        self.runs = []
        self.pending = None
        self.worker.stop()
        for t in (self.scrub_timer, self.blank_timer):
            if t:
                GLib.source_remove(t)
        self.scrub_timer = self.blank_timer = None


class Player:
    """ plays the clip in the editor's view. GStreamer (GTK's media player) plays it when it is known to
    keep up with the picture. When it isn't known, ffmpeg's frames play (shown as they are decoded) while
    GStreamer is tried beside them, unseen: it takes over once it shows it keeps up. When it is known not
    to, ffmpeg's frames play, with GStreamer for the sound when it decodes only that. What it is doing is
    always one of these states, and only _set changes it (and the play button with it): """
    IDLE = "idle"          # not playing: the view shows a still, or GStreamer's paused picture
    STARTING = "starting"  # GStreamer alone, getting ready: it plays from `pending` once it is
    GST = "gst"            # GStreamer plays the picture and the sound
    FRAMES = "frames"      # ffmpeg's frames play, without sound
    TRIAL = "trial"        # ffmpeg's frames play, and GStreamer beside them on trial (only its sound heard)
    SOUND = "sound"        # ffmpeg's frames play, and GStreamer only the sound (it can't decode the picture)
    WITH_FRAMES = (FRAMES, TRIAL, SOUND)

    PLAY_CHECK_MIN = 0.5   # GStreamer is trusted once it has kept up for this long,
    PLAY_CHECK_SECS = 2.0  # and given up on if it hasn't by this long
    MIN_PLAY_FPS = 12      # fewer pictures a second than this (or than 40 % of the clip's) is not keeping up
    PLAY_TRIES = 3         # GStreamer too slow or failing this often: it isn't tried again for the clip
    START_SECS = 5.0       # GStreamer not ready this long after it was asked to play: ffmpeg's frames play
    PLAY_SIDE = 960        # frames played from ffmpeg are at most this big: decoding is what takes the time;
                           # this keeps piping and drawing each one cheap

    def __init__(self, ed):
        """ ed: the ClipEditor. Its view shows what plays; the player reads its clip, mode, playhead and
        kept part, and tells it where the playhead is (player_moved) and whether it plays (player_state) """
        self.ed = ed
        self.clip = ed.clip
        self.state = self.IDLE
        self.media = None        # GStreamer's player (a Gtk.MediaFile), kept while paused
        self.media_path = None   # the file it plays: the clip's, or its stabilized preview
        self.media_offset = 0.0  # clip time at the start of that file
        self.pending = None      # where GStreamer starts once it is ready (STARTING, or beside the frames)
        self.ended = False       # GStreamer stopped at the end of the kept part: the still takes over
        self.frames = None       # ffmpeg's frames playing: see _start_frames
        self.check = None        # in TRIAL: how GStreamer keeps up, {"t0", "frames"}
        self.banner = None       # the text of the banner about playing from ffmpeg's frames, while it shows
        self.start_timer = None  # while GStreamer gets ready to play: gives up on it after START_SECS

    @property
    def busy(self):
        """ playing, or about to: a still mustn't take its place """
        return self.state != self.IDLE

    @property
    def playing_preview(self):
        """ GStreamer has the stabilized preview, not the clip """
        return self.media is not None and self.media_path != self.clip.path

    def _set(self, state):
        self.state = state
        self.ed.player_state(state != self.IDLE)

    # ----- what the editor asks for

    def toggle(self):
        if self.state in self.WITH_FRAMES:
            self._stop_frames()
        elif self.state == self.GST:
            self.media.pause()  # (notify::playing makes it IDLE)
        elif self.state == self.STARTING:  # pressed again before it began: don't start after all
            self.pending = None
            self.ed.view.set_paintable(None)  # back to the still
            self._set(self.IDLE)
            self.ed.stills.request(force=True)
        else:
            self._start()

    def seek(self, t):
        """ the playhead was moved to t. ffmpeg's frames stop (the still from there follows); GStreamer
        playing, or getting ready to, goes on from t: then True (no still is wanted) """
        self._stop_frames(show=False)
        if self.state == self.GST:
            self.media.seek(self._media_us(t))
            return True
        if self.state == self.STARTING:
            self.pending = t
            return True
        return False

    def pause(self):
        self._stop_frames(show=False)
        self.pending = None
        if self.media is not None:
            self.media.pause()
        self._set(self.IDLE)

    def release(self):
        """ let GStreamer's player go (and stop ffmpeg's frames): the clip or its preview changed, or the
        editor closes """
        self._drop_media()

    def update_mute(self):
        if self.media is not None:
            self.media.set_muted(self.clip.muted or self.ed.main.mute_all)

    def show_status(self, reason=None, detail=None):
        """ the banner that says the clip has no real-time playback (and why) """
        c = self.clip
        reason = reason or c.play_fallback
        if not reason or c.is_image:
            return
        codec = (c.vcodec or "unknown").upper()
        if reason == "no decoder":
            text = ("GStreamer has no decoder for this video's picture ({}), so it plays from the frames ffmpeg "
                    "decodes, which may be less smooth.\n{}".format(codec, install_hint("codecs")))
        elif reason == "too slow":
            text = ("GStreamer couldn't play this video's picture ({}) in real time, so it plays from the "
                    "frames ffmpeg decodes{}.".format(codec, ", without sound" if c.play_fallback else
                                                      " (GStreamer is tried again next time)"))
        else:
            text = ("GStreamer couldn't play this video{}, so it plays from the frames ffmpeg decodes, without "
                    "sound{}.".format(" ({})".format(detail) if detail else "", "" if c.play_fallback else
                                      " (GStreamer is tried again next time)"))
        self.banner = text
        self.ed.show_problem(text)

    # ----- starting

    def _start_time(self):
        """ from the playhead, or from the start of the kept part when it is at its end """
        start = self.ed.position
        last = self.ed._kept_bounds()[1]
        return start if self.clip.trim_in <= start < min(self.ed._out() - 0.05, last - 1e-3) else self.clip.trim_in

    def _start(self):
        c = self.clip
        if not self.ed.preview_video() and not c.play_ok and self.ed.caps.ffmpeg:
            # not known whether GStreamer plays this picture in real time: ffmpeg's frames start at once,
            # and GStreamer plays beside them (its sound only) until it shows it keeps up. Known not to,
            # it still plays the sound when it has no decoder for the picture (so decodes only the sound)
            trial = c.play_fallback is None
            sound = trial or (c.play_fallback == "no decoder" and c.has_audio)
            m = self._ensure_media(beside_frames=True) if sound else None  # (first: it stops any playing)
            self._start_frames(trial=trial and m is not None)
            if m is None or self.frames is None:
                return
            if trial:
                self.check = {"t0": None, "frames": 0}
            self._set(self.TRIAL if trial else self.SOUND)
            self._play_media(m, self.frames["start"])
            return
        m = self._ensure_media()
        if m is None:
            return
        self.ed.stills.cancel()
        self.ed.view.set_paintable(m)
        self._set(self.STARTING)
        self._play_media(m, self._start_time())

    def _play_media(self, m, t):
        """ GStreamer plays from t: now, or once it is ready (_on_media_prepared) """
        if m.is_prepared():
            self.pending = None
            m.seek(self._media_us(t))
            m.play()
        else:
            self.pending = t
            self._stop_start_timer()
            self.start_timer = GLib.timeout_add(int(self.START_SECS * 1000), self._start_overdue, m)

    def _stop_start_timer(self):
        if self.start_timer is not None:
            GLib.source_remove(self.start_timer)
            self.start_timer = None

    def _start_overdue(self, m):
        """ GStreamer still isn't ready START_SECS after it was asked to play: on some systems it gets stuck
        without saying why. ffmpeg's frames play instead (or go on alone), as when it fails """
        self.start_timer = None
        if m is not self.media or self.pending is None or m.is_prepared():
            return False
        why = "it wasn't ready after {:g} seconds".format(self.START_SECS)
        log("GStreamer {}: playing ffmpeg's frames instead for".format(why), self.clip.path)
        if self.state == self.TRIAL:  # beside the frames: they go on alone
            self._gst_failed("error", why)
        elif self.state == self.SOUND:  # it was to play only the sound: the frames go on without it
            self._drop_media(keep_frames=True)
        elif self.state == self.STARTING:
            c = self.clip
            frames = not self.ed.preview_video() and self.ed.caps.ffmpeg
            self._drop_media()
            if frames:  # not known to play it after all: it is on trial again next time
                c.play_ok = False
                c.play_failures += 1
                if c.play_failures >= self.PLAY_TRIES:
                    c.play_fallback = "error"
                self._start_frames()
                self.show_status("error", why)
            else:
                self.ed.stills.request(force=True)
                self.ed.show_problem("Playback isn't available: GStreamer {}. You can still scrub through the "
                                     "clip with the bar below.".format(why))
        return False

    def _media_us(self, t):
        """ clip time -> position in the playing file, in microseconds """
        return int(max(0.0, t - self.media_offset) * 1e6)

    # ----- GStreamer

    def _ensure_media(self, beside_frames=False):
        """ GStreamer's player for the clip (or its stabilized preview), or None when it can't be made.
        With beside_frames, ffmpeg's frames are about to play: they play alone then, and the banner says so """
        src = self.ed.media_source()
        if src is None:
            return None
        path, offset = src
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
            if beside_frames:
                self._gst_failed("error", err)
            else:
                self.ed.show_problem("Playback isn't available ({}). You can still scrub through the clip with "
                                     "the bar below.\n{}".format(err, install_hint("media")))
            return None
        m.connect("notify::timestamp", self._on_media_time)
        m.connect("notify::prepared", self._on_media_prepared)
        m.connect("notify::playing", self._on_media_playing)
        m.connect("notify::error", self._on_media_error)
        m.connect("invalidate-contents", self._on_media_frame)
        self.media, self.media_path, self.media_offset = m, path, offset
        self.update_mute()
        return m

    def _drop_media(self, keep_frames=False):
        """ let GStreamer's player go; with keep_frames, ffmpeg's frames go on playing """
        m = self.media
        self._stop_start_timer()
        if m is not None:
            m.pause()
            view = self.ed.view
            if view.paintable is m:
                view.set_paintable(None)
                if not self.ed.stills.is_current():
                    view.set_blank(True)  # the still from before it played, of another time now
            self.media = self.media_path = None
        self.pending = None
        self.check = None
        if not keep_frames:
            self._stop_frames(show=False)
        self._set(self.FRAMES if self.frames is not None else self.IDLE)

    def _on_media_prepared(self, m, _pspec):
        if m is not self.media or not m.is_prepared():
            return
        self._stop_start_timer()
        c = self.clip
        if not m.has_video():
            if self.media_path == c.path and not self.ed.preview_video() and not c.play_ok and self.ed.caps.ffmpeg:
                # GStreamer opened the file but has no decoder for its picture: it would play only the sound
                # under a still picture, so ffmpeg's frames play it
                if self.state == self.TRIAL:  # on trial beside them: they go on alone
                    self._gst_failed("no decoder")
                    return
                if c.play_fallback != "no decoder":  # they stopped before it was ready: known for next time
                    c.play_fallback = "no decoder"
                    self.show_status("no decoder")
                if self.frames is None:  # they stopped meanwhile: its sound doesn't start on its own
                    self._drop_media()
                    return
            elif self.frames is None:
                self._drop_media()
                self.ed.stills.request(force=True)
                self.ed.show_problem(
                    "This video can't be played here: GStreamer has no decoder for its picture ({}), so only "
                    "the sound would play. Scrubbing with the bar below still works, and combining isn't "
                    "affected (that uses ffmpeg).\n{}".format(c.vcodec.upper() or "this format",
                                                             install_hint("codecs")))
                return
        if self.pending is not None:
            self._play_media(m, self.pending)

    def _on_media_playing(self, m, _pspec):
        if m is not self.media or self.state in self.WITH_FRAMES:  # beside the frames: they are what plays
            return
        if m.get_playing():
            self._set(self.GST)
        else:
            if self.state == self.GST:
                self._set(self.IDLE)
            self.ed.stills.forget()
            if self.ended:
                # its picture may be of the frame after the kept part (it gets there before it says so):
                # the still of the last frame in it replaces it, once the playhead is there
                self.ended = False
                idle(self._ended_still, m)

    def _ended_still(self, m):
        if m is self.media and not self.busy:
            self.ed.stills.request(force=True)

    def _on_media_time(self, m, _pspec):
        if m is not self.media or not m.get_playing():
            return
        t = m.get_timestamp() / 1e6 + self.media_offset
        last = self.ed._kept_bounds()[1]
        if t >= last - 1e-3:  # at the last frame of the kept part: it stops there
            self.ended = self.state == self.GST  # (before pausing: that tells it has stopped at once)
            m.pause()
            t = last
        if self.state == self.TRIAL:  # ffmpeg's frames move the playhead meanwhile
            verdict = self._check_keeping_up(t)
            if verdict == "ok":
                self._gst_passed()
            elif verdict == "slow":
                self._gst_failed("too slow")
            return
        if self.state in self.WITH_FRAMES:  # only its sound plays: ffmpeg's frames move the playhead
            return
        self.ed.player_moved(t)

    def _on_media_frame(self, m):
        if m is self.media and self.state == self.TRIAL and self.check["t0"] is not None:
            self.check["frames"] += 1

    def _on_media_error(self, m, _pspec):
        err = m.get_error()
        if not err or m is not self.media:
            return
        if self.state == self.TRIAL:  # ffmpeg's frames go on
            log("GStreamer can't play it ({}): playing ffmpeg's frames instead for".format(err.message),
                self.clip.path)
            self._gst_failed("error", err.message)
        elif self.state in self.WITH_FRAMES:  # it played only the sound: the frames go on
            log("GStreamer stopped playing the sound ({}) for".format(err.message), self.clip.path)
            self._drop_media(keep_frames=True)
        else:
            self.ed.show_problem("Playback stopped: {}\nScrubbing with the bar below still works.".format(
                err.message))
            self._drop_media()
            self.ed.stills.request(force=True)

    # ----- GStreamer on trial

    def _check_keeping_up(self, t):
        """ while GStreamer plays the clip on trial: "ok" once it shows enough of its frames a second,
        "slow" if it hasn't by the end of the trial, else None (not known yet) """
        chk = self.check
        if chk["t0"] is None or t < chk["t0"]:
            chk["t0"], chk["frames"] = t, 0
            return None
        played = t - chk["t0"]
        shown = chk["frames"] / max(played, 0.001)
        enough = shown >= min(self.MIN_PLAY_FPS, 0.4 * float(self.clip.fps or 30))
        if played >= self.PLAY_CHECK_MIN and enough:
            return "ok"
        out = self.ed._out()
        window = min(self.PLAY_CHECK_SECS, max(self.PLAY_CHECK_MIN, 0.6 * (out - self.clip.trim_in)))
        if played < window and t < out - 0.05:
            return None
        if played < 0.4:  # the kept part is too short to tell
            return None
        if enough:
            return "ok"
        log("GStreamer shows {:.1f} frames a second: playing ffmpeg's frames instead for".format(shown),
            self.clip.path)
        return "slow"

    def _gst_passed(self):
        """ GStreamer keeps up: its picture (with its sound) takes over from ffmpeg's frames """
        c = self.clip
        c.play_ok = True
        c.play_fallback, c.play_failures = None, 0
        self.check = None
        if self.banner is not None:
            self.ed.hide_problem(self.banner)  # what it said (too slow, an error) has passed
            self.banner = None
        self.ed.stills.cancel()
        self.ed.view.set_paintable(self.media)
        self._stop_frames(show=False)  # (GStreamer, in the view now, plays on)
        playing = self.media.get_playing()  # it may have just stopped at the end
        self._set(self.GST if playing else self.IDLE)
        if not playing:
            self.ed.stills.forget()

    def _gst_failed(self, reason, detail=None):
        """ GStreamer can't play the clip's picture in real time: ffmpeg's frames go on playing. With no
        decoder for the picture that is so for good; too slow or an error may pass (the computer was busy,
        say), so later plays try again, up to PLAY_TRIES times. GStreamer goes on playing the sound unless
        it failed, or was too slow for the last time (it decodes the picture too, which would slow ffmpeg's
        frames on every later play, so those are without sound). """
        c = self.clip
        c.play_failures += 1
        if reason == "no decoder" or c.play_failures >= self.PLAY_TRIES:
            c.play_fallback = reason
        self.check = None
        m = self.media
        if reason != "error" and m is not None and c.has_audio and c.play_fallback != "too slow":
            if self.frames is not None:
                self._set(self.SOUND)
            if self.pending is not None and m.is_prepared():  # it hadn't started: it starts here
                self._play_media(m, self.ed.position)
        else:
            self._drop_media(keep_frames=True)
        self.show_status(reason, detail)
        fp = self.frames
        if fp is not None and fp["niced"]:  # no longer a trial: what plays gets the time it needs
            self._start_frames()

    # ----- ffmpeg's frames

    def _start_frames(self, trial=False):
        """ play by showing the frames ffmpeg decodes as they come, for a video GTK can't play. ffmpeg
        reads the clip no faster than real time (-re), so this is slower only when decoding is. With trial,
        GStreamer is tried beside it: ffmpeg runs at a lower priority then, so the trial is fair. """
        c, caps = self.clip, self.ed.caps
        self._stop_frames(show=False, keep_sound=True)
        if not caps.ffmpeg:
            return
        start = self._start_time()
        end = self.ed._out()
        w, h = frame_size(c.vw, c.vh, self.PLAY_SIDE)
        fps = float(c.fps or 30)
        # exactly `fps` frames a second (a variable frame rate is evened out), so frame n is at n / fps
        cmd = ([caps.ffmpeg, "-nostdin", "-hide_banner", "-loglevel", "error", "-re"]
               + (["-ss", secs(start)] if start > 0 else []) + ["-t", secs(end - start), "-i", c.path,
               "-map", "0:{}".format(c.video_index), "-vf", frame_filter(caps, w, h, c.orient, c.color),
               "-r", secs(fps), "-f", "rawvideo", "-pix_fmt", "rgb24", "pipe:1"])
        # the reader keeps only the newest frame: if drawing falls behind, frames are skipped, not queued
        fp = {"job": Job(name="frame play"), "lock": threading.Lock(), "latest": None, "pending": False,
              "w": w, "h": h, "start": start, "niced": trial}
        self.frames = fp
        self.ed.stills.cancel()
        if self.state not in (self.TRIAL, self.SOUND):
            self._set(self.FRAMES)

        def run():
            job, size, err = fp["job"], w * h * 3, None
            try:
                p = job.popen(cmd, background=trial, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE)
                # read as it comes: a damaged video can make ffmpeg write so many errors that, unread, they
                # would fill the pipe and stop it
                tail = deque(maxlen=40)
                reader = threading.Thread(target=lambda: tail.extend(
                    line.decode("utf-8", "replace").rstrip() for line in p.stderr), daemon=True,
                    name="frame-play-errors")
                reader.start()
                try:
                    n = 0
                    while not job.cancelled:
                        data = p.stdout.read(size)
                        if len(data) < size:
                            break
                        with fp["lock"]:
                            fp["latest"] = (start + n / fps, data)
                            show, fp["pending"] = not fp["pending"], True
                        n += 1
                        if show:
                            idle(self._frames_show, fp)
                    p.wait()
                    reader.join(5)
                    if p.returncode and not job.cancelled:
                        err = ffmpeg_summary("\n".join(tail)) or "ffmpeg failed (exit code {})".format(p.returncode)
                finally:
                    _kill(p)
                    job._release(p)
            except Cancelled:
                pass
            except UserError as e:
                err = str(e)
            idle(self._frames_ended, fp, err)
        threading.Thread(target=run, daemon=True, name="frame-play").start()

    def _frames_show(self, fp):
        with fp["lock"]:
            latest, fp["latest"], fp["pending"] = fp["latest"], None, False
        if fp is not self.frames or latest is None:
            return
        t, data = latest
        if t >= self.ed._out():  # the end was moved before it while it played: it stops there
            self._stop_frames()
            return
        self.ed.view.set_texture(rgb_texture(fp["w"], fp["h"], data))
        pos = min(max(t, self.clip.trim_in), self.ed._kept_bounds()[1])
        self.ed.stills.showing(pos)  # (the still is gone: a seek back to its time must fetch it again)
        self.ed.player_moved(pos)

    def _frames_ended(self, fp, err):
        if fp is not self.frames:
            return
        self._stop_frames()
        if err:
            self.ed.show_problem("Playing with ffmpeg stopped: {}\nScrubbing with the bar below still works."
                                 .format(err))

    def _stop_frames(self, show=True, keep_sound=False):
        """ stop ffmpeg's frames; with show, the sharp still of where they stopped follows. GStreamer
        beside them stops too, unless keep_sound (the frames start again at once) """
        fp = self.frames
        if fp is None:
            return
        self.frames = None
        fp["job"].cancel()
        if keep_sound:
            return
        if self.media is not None and self.ed.view.paintable is not self.media:
            # GStreamer beside them (on trial, or playing the sound) stops too
            self.check = None
            self.pending = None
            self.media.pause()
        self._set(self.IDLE)
        if show:
            self.ed.stills.forget()
            self.ed.stills.request(force=True)


class ClipEditor(Gtk.Box):
    """ crop, trim, stabilize and mute one clip: the panel beside the list in the main window. Its Stabilize
    tab has the stabilization settings; its Split tab (SplitTab) splits the clip into pieces instead; its
    Subtitles tab has the clip's subtitle files. The Trim section is in every tab. """
    STRIP_COUNT = STRIP_COUNT

    def __init__(self, main, clip, carry=None):
        """ carry: what the panel of this clip that this one replaces was showing (picture()) """
        super().__init__(orientation=Gtk.Orientation.VERTICAL, hexpand=True, vexpand=True)
        self.main, self.clip, self.app = main, clip, main.app
        self.caps = self.app.caps
        self.updating = Quiet()
        # carry on where you were last time this clip was shown
        self.position = clip.edit_position if clip.edit_position is not None else clip.trim_in
        end = min(clip.trim_out if clip.trim_out is not None else clip.duration, clip.duration)
        self.position = min(max(clip.trim_in, self.position), max(clip.trim_in, end - 0.001))  # in the kept part
        self.mode = "original"
        self.tab = "edit"  # or "stabilize", "split" or "subtitles"
        self.split_tab = None  # made when first shown
        self.stab_timer = None
        self.stab_message = None  # what the view says about the stabilized view, while it says it
        self.marking = False  # a box drawn on the picture marks the object to follow (set_marking)
        self.lost_spans = []  # where the object followed was lost: [(start, end)] (times of the clip)
        self.zoom_timer = None  # until the filmstrip of a changed trim is asked for
        # what the Stabilize tab's list of marks shows, and the idle that fills it (_show_marks); here, not
        # with the tab: a picture has no Stabilize tab, but dispose() still looks at it
        self.marks_key, self.marks_idle = None, None
        # the Subtitles tab's rows, and the Edit tab's line about them (_refresh_subtitles): none yet
        self.sub_rows, self.subs_summary = [], None
        # (before the widgets: setting them up can move the playhead)
        self.stills = StillFrames(self)  # the sharp frame at the playhead while it doesn't play
        self.player = Player(self)

        left = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6, margin_top=6, margin_bottom=6,
                       margin_start=14, hexpand=True)  # clear of the divider's grab area
        self.banner = label("", css="vc-banner warning", wrap=True, visible=False)
        left.append(self.banner)
        self.view = FrameView()
        self.view.subtitle_at = self._subtitle_now
        self.view.set_source(clip.vw, clip.vh, clip.vsar)
        self.view.paintable_orient = clip.orient
        self.view.paintable_natural = (clip.width * float(clip.sar), clip.height)
        self.view.on_crop_changed = self._crop_from_view
        self.view.on_drag_end = self._changed  # the output size, held while dragging, catches up
        self.view.stab_at = self._stab_move
        self.view.track_at = self._track_box
        self.view.on_mark = self._marked
        left.append(self.view)
        # frames for the scrub preview: time (to 0.1 s) -> texture, the middle one large, the strips small
        # the hover preview: the frame under the pointer enlarged, and strips of frames beside it. What is
        # under way is finished even when the pointer moves on: the next request often wants it too
        self.middle_frames = FrameCache(12, "preview-{}".format(clip.id))
        self.side_frames = FrameCache(80, "previews-{}".format(clip.id))
        self.preview_at = None
        self.timeline = Timeline(self._on_timeline, self._on_scrub_preview, self._on_trim_handle)
        self.timeline.frame_step = self._trim_frame_step
        self.scrub_preview = ScrubPreview(self.timeline)
        # the Split tab's frames either side of a split point, and its graph of the cuts, go here
        self.split_slot = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6, visible=False)
        left.append(self.split_slot)
        left.append(self.timeline)
        left.append(self._build_controls())
        top = Gtk.Box(spacing=8, margin_top=8, margin_bottom=8, margin_start=8, margin_end=8)
        tabs = Gtk.Box(css_classes=["linked", "mode-switch"], visible=not clip.is_image)
        self.tab_buttons = {}
        for name, text, tip in (("edit", "Edit", "Crop, turn, trim or mute the clip"),
                                ("split", "Split", "Split the clip into pieces: at its scene cuts, or where "
                                                   "you choose (S)"),
                                ("stabilize", "Stabilize", "Steady a shaky camera, or follow an object "
                                                           "(keep it in the middle of the picture)"),
                                ("subtitles", "Subtitles", "Add subtitle files (.srt): as many languages as you "
                                                           "like, each a subtitle track of the video")):
            b = Gtk.ToggleButton(label=text, active=name == "edit", group=self.tab_buttons.get("edit"),
                                 tooltip_text=tip)
            b.connect("toggled", lambda b, n=name: b.get_active() and not self.updating and self.set_tab(n))
            tabs.append(b)
            self.tab_buttons[name] = b
        top.append(tabs)
        name = label(ellipsize=Pango.EllipsizeMode.MIDDLE, hexpand=True)
        name.set_markup("<b>{}</b>".format(GLib.markup_escape_text(clip.name)))
        name.set_tooltip_text(clip.path)
        top.append(name)
        body = Gtk.Box(vexpand=True)
        body.append(left)
        # a fixed width, so the picture doesn't jump about when clicking from clip to clip
        self.side_stack = Gtk.Stack()
        self.side_stack.set_size_request(340, -1)
        self.side_stack.add_named(self._side_page(self._build_sidebar()), "edit")
        if not clip.is_image:
            self.side_stack.add_named(self._build_stab_page(), "stabilize")
            self.side_stack.add_named(self._build_subs_page(), "subtitles")
        body.append(self.side_stack)
        # the scrub preview lies over the whole panel, the side bar too, so its frames can be large
        content = Gtk.Box(orientation=Gtk.Orientation.VERTICAL)
        content.append(top)
        # a line under the title row: the side bar's scroll shade starts there, rather than seeming to come
        # from under the tab buttons
        content.append(Gtk.Separator())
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

        # until the frame at the playhead comes: the one the panel this replaces had (so rebuilding it
        # doesn't flash), or a picture's thumbnail. Not a video's: it is of another time (a little way in),
        # and showing it, then the frame here, would flash; the checkerboard says the frame is on its way
        if carry is not None and carry[1][0] == self.stills.source() \
                and abs(carry[2] - self.position) <= self.stills._half_frame():
            self.view.set_texture(carry[0])
            self.stills.shown, self.stills.shown_pos = carry[1], carry[2]
        elif clip.is_image and clip.thumb_fits():
            self.view.set_texture(clip.thumb)
        self._sync_from_clip()
        self._request_strip()
        self._request_zoomed_strip()
        self.stills.request()
        self.player.show_status()
        if clip.stab_on:
            self.app.request_stab(clip, priority=1)
        if not clip.is_image:
            self._track_changed()  # (where the object was lost, if it was tracked before this panel was made)
        if main.editor_tab != "edit" and not clip.is_image:
            self.set_tab(main.editor_tab)
        self._apply_mode()

    # ----- layout

    def _side_page(self, box):
        """ a page of the side bar: it scrolls, shaded at an edge with more settings past it """
        side = Gtk.ScrolledWindow(hscrollbar_policy=Gtk.PolicyType.NEVER, hexpand=False)
        side.add_css_class("scroll-shade")
        side.set_child(box)
        self._wheel_scrolls(side)
        return side

    def _wheel_scrolls(self, side):
        """ the wheel scrolls the side bar, even over a number box: GTK would change the number under the
        pointer instead (and take the focus) as it comes by. Once a box has the focus, it is its own. """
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

    def set_tab(self, name):
        """ show the Edit, Split, Stabilize or Subtitles tab. The picture, the timeline and the Trim section are
        in each.
        A stabilized clip is shown stabilized in each (with vid.stab; deshake's only in the Stabilize tab: see
        _apply_mode); in the Stabilize tab, as its Preview section says.
        The Split tab shows the whole frame (no crop). """
        if self.clip.is_image:
            name = "edit"
        split = name == "split"
        with self.updating:
            self.tab_buttons[name].set_active(True)
        if name == self.tab:
            return
        if name != "stabilize":
            self.set_marking(False)
        self.tab = self.main.editor_tab = name
        root = self.get_root()
        focus = root.get_focus() if root is not None else None
        if focus is not None and focus.is_ancestor(self.side_stack):
            # (Split Video, say: its page goes, and GTK would give the focus to the next box that takes it,
            # which can be a trim time, whose frames then show over the picture until it loses the focus)
            self.grab_focus()
        if split and self.split_tab is None:
            self.split_tab = SplitTab(self, self.main.split_state(self.clip))
            self.split_slot.append(self.split_tab.strip)
            self.split_slot.append(self.split_tab.graph)
            self.side_stack.add_named(self.split_tab.page, "split")
            self._wheel_scrolls(self.split_tab.scroller)
        self.trim_box.get_parent().remove(self.trim_box)
        slot = (self.split_tab.trim_slot if split else self.stab_trim_slot if name == "stabilize"
                else self.subs_trim_slot if name == "subtitles" else self.trim_home)
        slot.append(self.trim_box)
        if self.trim_sep is not None:
            self.trim_sep.set_visible(name == "edit")  # (the first section in the others)
        self.side_stack.set_visible_child_name(name)
        self.split_slot.set_visible(split)
        self.add_split_btn.set_visible(split)
        if split:
            self.split_tab.cuts_changed()
            self.timeline.update(lost=[])
        self.view.editable = not split
        self._sync_from_clip()
        self._update_track_marks()
        self._update_subtitle_lanes()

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
        self.add_split_btn = Gtk.Button(label="Split Here", visible=False,
                                        tooltip_text="Place a split point at this frame (S)")
        self.add_split_btn.connect("clicked", lambda *_: self.split_tab and self.split_tab.place_at_playhead())
        row.append(self.add_split_btn)
        if c.is_image:
            for w in (row, self.timeline):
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
        # as high as the side boxes, and no higher: its vexpand set (to False) keeps the label's from passing up
        # to the side bar, where the box would take any height to spare
        kept = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, valign=Gtk.Align.FILL, vexpand=False)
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
            # in frames, the output's: a picture has none of its own
            self.image_dur = TimeBox(0.1, 3600, c.image_duration, self._image_duration_changed, length=True,
                                     frames=lambda: (self.main.output_fps(), None), step=0.5, digits=1, width=6)
            self.image_dur_label = label("")
            g.attach(self.image_dur_label, 0, 0, 1, 1)
            g.attach(self.image_dur, 1, 0, 1, 1)
        else:
            # trim, with a button in the heading that undoes it. It is in both tabs: moved to the one shown
            self.trim_home = Gtk.Box(orientation=Gtk.Orientation.VERTICAL)
            box.append(self.trim_home)
            self.trim_box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6)
            self.trim_home.append(self.trim_box)
            self.trim_reset = reset_button("Undo the trim: keep the whole clip")
            self.trim_reset.connect("clicked", lambda *_: self.clear_trim())
            # the units are in the heading, which leaves the rows room for Use Current
            self.trim_units = label("", css="hint")
            self._section(self.trim_box, "Trim", beside=self.trim_reset, end=[self.trim_units])
            first = self.trim_box.get_first_child()
            self.trim_sep = first if isinstance(first, Gtk.Separator) else None
            g = self._grid(self.trim_box)
            # + and - move a frame; a typed time goes to the nearest frame, a typed frame number to that frame
            self.trim_in_spin = TimeBox(0, c.duration, 0, self._trim_from_spins, self._frame_times,
                                        on_typing=self._trim_typing)
            self.trim_out_spin = TimeBox(0, c.duration, c.duration, self._trim_from_spins, self._frame_times,
                                         on_typing=self._trim_typing)
            self.trim_labels = (label("Start"), label("End"))
            for row, (s, which) in enumerate(((self.trim_in_spin, "in"), (self.trim_out_spin, "out"))):
                focus = Gtk.EventControllerFocus()  # while one has the focus, the preview shows its frames
                focus.connect("enter", lambda _c, w=which: self.timeline.select(w, by="spin"))
                focus.connect("leave", lambda _c, w=which: self.timeline.unselect(w, by="spin"))
                s.add_controller(focus)
                use = Gtk.Button(label="Use Current", tooltip_text="Start the clip at the frame shown (I)"
                                 if which == "in" else "End the clip at the frame shown (O)")
                use.connect("clicked", lambda *_, w=which: self.set_trim_in() if w == "in" else self.set_trim_out())
                g.attach(self.trim_labels[row], 0, row, 1, 1)
                g.attach(s, 1, row, 1, 1)
                g.attach(use, 2, row, 1, 1)
            self.trim_label = label("", css="hint")
            self.trim_box.append(self.trim_label)
        self._show_unit_labels()

        if not c.is_image:
            # split: in the Split tab
            open_split = Gtk.Button(label="Split Video", tooltip_text="Split the clip into pieces (S)")
            open_split.connect("clicked", lambda *_: self.set_tab("split"))
            self._section(box, "Split", end=[open_split])
            box.append(label("Cut the clip into pieces at its scene cuts, or where you choose: as clips in this "
                             "list, or as video files.", css="hint", wrap=True))

            # stabilization: in the Stabilize tab
            open_stab = Gtk.Button(label="Stabilize Video", tooltip_text="Steady a shaky camera: preview it, "
                                   "and choose how")
            open_stab.connect("clicked", lambda *_: self.set_tab("stabilize"))
            self._section(box, "Stabilize", end=[open_stab])
            self.stab_summary = label("", css="hint", wrap=True)
            box.append(self.stab_summary)

            # subtitles: in the Subtitles tab
            open_subs = Gtk.Button(label="Subtitles", tooltip_text="Add subtitle files (.srt), in as many "
                                   "languages as you like")
            open_subs.connect("clicked", lambda *_: self.set_tab("subtitles"))
            self._section(box, "Subtitles", end=[open_subs])
            self.subs_summary = label("", css="hint", wrap=True, wrap_mode=Pango.WrapMode.WORD_CHAR)
            box.append(self.subs_summary)

        # audio
        self.mute_switch = Gtk.Switch(sensitive=c.has_audio)
        self.mute_switch.connect("notify::active", lambda *_: self._mute_changed())
        self._section(box, "Mute this clip", self.mute_switch)
        if not c.has_audio:
            box.append(label("This clip has no sound.", css="hint"))

        return box

    def _build_stab_page(self):
        """ the Stabilize tab's side bar: the Trim section (moved here while it is shown), then the Stabilize
        section: what the frames are moved for (to steady the camera, or to follow an object), the button
        that does it (or stops), how it is going, the object's marks (following it), then the settings """
        c = self.clip
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6, margin_start=12, margin_end=12,
                      margin_bottom=12, margin_top=6)
        self.stab_trim_slot = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6)
        box.append(self.stab_trim_slot)
        self._sections = 1  # (each section below gets a line above it)
        method = self.caps.stab_method
        if method == "vidstab":
            about = ("Two passes like OpenShot: track the camera's motion, then smooth its path and move each "
                     "frame to match.")
        elif method == "deshake":
            about = ("Using ffmpeg's basic deshake filter, because this ffmpeg has no vid.stab.\n"
                     + install_hint("vidstab"))
        else:
            about = "Not available: this ffmpeg has neither vid.stab nor deshake.\n" + install_hint("vidstab")
        self._section(box, "Stabilize", help=(
            "Steady Camera: " + (about if method == "vidstab" else "smooth the camera's path.") + "\n\n"
            "Follow Object: mark an object (drag a box around it) and it is kept in the middle of the picture, "
            "or of the crop. It is tracked from each mark on, and back to the start from the first one: where "
            "the box slips off it, go to that frame and mark it again (M)."))
        row = Gtk.Box(css_classes=["linked", "mode-switch"], halign=Gtk.Align.START)
        self.purpose_btns = {}
        for key, text, tip in (("steady", "Steady Camera", "Smooth a shaky camera's path"),
                               ("follow", "Follow Object", "Keep an object you mark in the middle of the picture "
                                                           "(of the crop), as if the camera followed it")):
            b = Gtk.ToggleButton(label=text, tooltip_text=tip)
            if self.purpose_btns:
                b.set_group(self.purpose_btns["steady"])
            b.connect("toggled", lambda b, key=key: b.get_active() and self._purpose_picked(key))
            row.append(b)
            self.purpose_btns[key] = b
        box.append(row)
        row = Gtk.Box(spacing=6)
        self.stab_btn = Gtk.Button(label="Stabilize Clip", sensitive=method is not None)
        self.stab_btn.connect("clicked", lambda *_: self._stab_toggle())
        row.append(self.stab_btn)
        self.stab_bar = Gtk.ProgressBar(visible=False, hexpand=True, valign=Gtk.Align.CENTER)
        row.append(self.stab_bar)
        box.append(row)
        # (asking only for a narrow width, it wraps rather than widening the side bar)
        self.stab_status = label("", css="hint", wrap=True, max_width_chars=20)
        box.append(self.stab_status)
        self.steady_about = label(about, css="hint", wrap=True, selectable=True, visible=method != "vidstab")
        box.append(self.steady_about)
        # following an object: its marks
        self.follow_box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6)
        row = Gtk.Box(spacing=6)
        self.mark_btn = Gtk.ToggleButton(label="Mark Object", tooltip_text="Drag a box around the object on "
                                         "this frame (M). Esc stops.")
        self.mark_btn.connect("toggled", lambda b: self.updating or self.set_marking(b.get_active()))
        row.append(self.mark_btn)
        self.clear_marks_btn = Gtk.Button(label="Clear Marks", tooltip_text="Forget every mark of the object")
        self.clear_marks_btn.connect("clicked", lambda *_: self._clear_marks())
        row.append(self.clear_marks_btn)
        self.follow_box.append(row)
        self.marks_list = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=2)
        self.follow_box.append(self.marks_list)
        self.follow_hint = label("", css="hint", wrap=True, selectable=True, max_width_chars=20, visible=False)
        self.follow_box.append(self.follow_hint)
        self.opencv_btn = Gtk.Button(label="Download OpenCV", visible=False, halign=Gtk.Align.START,
                                     tooltip_text="Download OpenCV for Python (about 90 MB) into the folder of the "
                                     "downloaded tools, {}: nothing to install yourself".format(short_dir(speech_dir())))
        self.opencv_btn.connect("clicked", lambda *_: self.app.download_opencv())
        self.follow_box.append(self.opencv_btn)
        box.append(self.follow_box)
        g = self._grid(box)
        g.set_margin_top(6)
        st = c.stab
        self.smooth_spin = spin(1, MAX_SMOOTHING, 1, value=st['smoothing'], width=5,
                                cb=lambda: self._stab_changed())
        self.smooth_spin.set_tooltip_text("Frames before and after used to smooth the camera path. "
                                          "Higher = steadier, but slow pans lag more. "
                                          "OpenShot's smoothing window of N is about 1.7 × N here.")
        self.zoom_modes = ["auto", "adaptive", "none"]
        self.zoom_dd = dropdown(["Zoom to hide edges", "Adaptive zoom", "No zoom"],
                                self.zoom_modes.index(st['zoom_mode']), cb=lambda: self._stab_changed())
        self.extra_zoom = spin(-20, 50, 1, value=st['zoom'], width=5, cb=lambda: self._stab_changed())
        self.edges_dd = dropdown(["Fill with previous frame", "Black"], 0 if st['edges'] == 'keep' else 1,
                                 cb=lambda: self._stab_changed())
        self.shaky_spin = spin(1, 10, 1, value=st['shakiness'], width=5, cb=lambda: self._stab_changed())
        self.accuracy_spin = spin(1, 15, 1, value=st['accuracy'], width=5, cb=lambda: self._stab_changed())
        self.follow_smooth_spin = spin(0, MAX_SMOOTHING, 1, value=st['follow_smoothing'], width=5,
                                       cb=lambda: self._stab_changed())
        self.follow_smooth_spin.set_tooltip_text("Frames before and after used to smooth the path the picture "
                                                 "follows. Higher = calmer, but it lags behind quick moves.")
        self.hold_spin = spin(0, MAX_HOLD, 1, value=st['follow_hold'], width=5, cb=lambda: self._stab_changed())
        self.hold_spin.set_tooltip_text("The picture holds still while the object stays this near the middle "
                                        "(% of the picture's size), like a camera operator who only turns once "
                                        "it moves off. 0: always exactly in the middle.")
        self.follow_zooms = ["adaptive", "inside", "none"]
        self.follow_zoom_dd = dropdown(["Zoom in to hide edges", "Stay inside the picture", "No zoom"],
                                       self.follow_zooms.index(st['follow_zoom']), cb=lambda: self._stab_changed())
        self.follow_zoom_dd.set_tooltip_text(
            "Zoom in to hide edges: always in the middle, zooming in (gradually) as far as that needs.\n"
            "Stay inside the picture: no more zoom than Extra zoom; near the frame's edges it stops following. "
            "Crop the clip or zoom in to leave it room to move.\n"
            "No zoom: always in the middle; the edges show.")
        steady, follow, both = {"steady"}, {"follow"}, {"steady", "follow"}
        rows = [("Smoothing", self.smooth_spin, steady), ("Smoothing", self.follow_smooth_spin, follow),
                ("Hold still within %", self.hold_spin, follow),
                ("Zoom", self.zoom_dd, steady), ("Zoom", self.follow_zoom_dd, follow),
                ("Extra zoom %", self.extra_zoom, both), ("Edges", self.edges_dd, both),
                ("Shakiness", self.shaky_spin, steady), ("Accuracy", self.accuracy_spin, steady)]
        if method == "deshake":  # (deshake has only that setting)
            rows = [(n, w, p if w is self.edges_dd else p - steady) for n, w, p in rows]
        self.stab_rows = []  # (name label, widget, for which purposes)
        for i, (name, w, purposes) in enumerate(rows):
            lab = label(name)
            g.attach(lab, 0, i, 1, 1)
            g.attach(w, 1, i, 1, 1)
            self.stab_rows.append((lab, w, purposes))
        self.stab_controls = [w for _, w, _ in self.stab_rows]
        self._section(box, "Preview")
        row = Gtk.Box(css_classes=["linked", "mode-switch"], halign=Gtk.Align.START)
        self.preview_btns = {}
        for key, text, tip in (("original", "Original", "Show the clip as recorded"),
                               ("stabilized", "Stabilized", "Show the clip stabilized"),
                               ("compare", "Side by Side", "The clip as recorded at the left, stabilized at "
                                                           "the right (with the crop)")):
            b = Gtk.ToggleButton(label=text, tooltip_text=tip)
            if self.preview_btns:
                b.set_group(self.preview_btns["original"])
            b.connect("toggled", lambda b, key=key: b.get_active() and self._preview_picked(key))
            row.append(b)
            self.preview_btns[key] = b
        box.append(row)
        return self._side_page(box)

    # ----- subtitles

    # the Language list's codes, in order: English first, a quick pick above a line, then every language (English
    # again among them)
    SUB_LANGS = ["eng", UNKNOWN_LANGUAGE] + [t for name, t, b, two in LANGUAGES]

    def _build_subs_page(self):
        """ the Subtitles tab's side bar: the Trim section (moved here while it is shown), then the clip's
        subtitle files, each with its language, its track's name, and the line it shows at the playhead """
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6, margin_start=12, margin_end=12,
                      margin_bottom=12, margin_top=6)
        self.subs_trim_slot = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6)
        box.append(self.subs_trim_slot)
        self._sections = 1  # (each section below gets a line above it)
        self._section(box, "Subtitles", help=(
            "SubRip (.srt) files, timed from the start of this video: trimming it trims them too.\n\n"
            "Each language (and name) is a subtitle track of the exported video, which viewers turn on in "
            "their player. Only the default track (Make default subtitles: the first file added is) is shown "
            "until they pick another. Where a clip has no subtitles in a language, its track shows nothing.\n\n"
            "The language is guessed from the file's name (Film.en.srt, Film_French.srt). Give two files "
            "of one language different names to keep them apart (\"English\" and \"English SDH\"); files with "
            "the same language and name, in different clips or the same one, are one track.\n\n"
            "Add Subtitles with AI makes subtitles of what is said, on this computer: Cohere Transcribe 2 "
            "recognizes the speech (OpenAI's Whisper, in the languages Transcribe 2 doesn't hear), and Mozilla's Firefox Translations models translate it (both are added; the "
            "translation is the default). A file's ⋯ menu edits its text, "
            "lays its lines out again, translates it, or times it to the speech. The tools are downloaded to {} the "
            "first time. What they make is kept in memory only, until the app closes: export the video, or use "
            "a file's Save As…, to keep it.".format(short_dir(speech_dir()))))
        self.subs_list = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6)
        box.append(self.subs_list)
        # the speech tools at work: what they do, how far, Cancel; or why they failed
        self.speech_box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=4, margin_top=6, visible=False)
        self.speech_label = label("", wrap=True, max_width_chars=20)
        self.speech_bar = Gtk.ProgressBar()
        speech_row = Gtk.Box(spacing=6)
        self.speech_details = Gtk.Button(label="Details", visible=False)
        self.speech_details.connect("clicked", lambda *_: self._speech_error_details())
        self.speech_cancel = Gtk.Button(label="Cancel")
        self.speech_cancel.connect("clicked", lambda *_: self.app.cancel_speech(self.clip))
        speech_row.append(self.speech_details)
        speech_row.append(self.speech_cancel)
        for w in (self.speech_label, self.speech_bar, speech_row):
            self.speech_box.append(w)
        box.append(self.speech_box)
        buttons = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6, margin_top=6)
        add = Gtk.Button(label="Add Subtitles from File…", tooltip_text="Add subtitle files (.srt) for this video")
        add.connect("clicked", lambda *_: self._pick_subtitles())
        buttons.append(add)
        self.transcribe_btn = Gtk.Button(label="Add Subtitles with AI…", tooltip_text="Make subtitles of what is "
                                         "said in it with a speech model (and translate them), on this computer")
        self.transcribe_btn.connect("clicked", lambda *_: self._transcribe())
        buttons.append(self.transcribe_btn)
        self.translate_btn = Gtk.Button(label="Add Translation…", visible=False,
                                        tooltip_text="Translate these subtitles into another language (with "
                                        "Mozilla's Firefox Translations models, on this computer)")
        self.translate_btn.connect("clicked", lambda *_: self._add_translation())
        buttons.append(self.translate_btn)
        self.side_by_side_btn = Gtk.Button(label="View Side by Side…", tooltip_text="Read all these subtitles "
                                           "at once, a column each, the lines that start together side by side")
        self.side_by_side_btn.connect("clicked", lambda *_: self._view_side_by_side())
        buttons.append(self.side_by_side_btn)
        box.append(buttons)
        self.sub_rows = []  # for each of clip.subtitles: (its info label, the label with its line at the playhead)
        self._show_subtitles()
        self._update_speech_status()
        return self._side_page(box)

    def _show_subtitles(self):
        """ (re)make the list of the clip's subtitle files """
        c = self.clip
        child = self.subs_list.get_first_child()
        while child is not None:
            nxt = child.get_next_sibling()
            self.subs_list.remove(child)
            child = nxt
        self.sub_rows = []
        if getattr(self, "side_by_side_btn", None) is not None:
            self.side_by_side_btn.set_sensitive(len(c.subtitles) > 1)
        if getattr(self, "translate_btn", None) is not None:
            self.translate_btn.set_visible(bool(c.subtitles))  # (once there are some, in any language)
        if not c.subtitles:
            self.subs_list.append(label("No subtitles. Add .srt files, in one language or several.", css="hint",
                                        wrap=True, max_width_chars=20))
        for i, (path, lang, title, default) in enumerate(c.subtitles):
            if i:
                self.subs_list.append(Gtk.Separator(margin_top=4, margin_bottom=4))
            head = Gtk.Box(spacing=6)
            if i < Timeline.SUB_LANES:  # (its colour on the timeline)
                head.append(colour_swatch(SUBTITLE_COLOURS[i % len(SUBTITLE_COLOURS)],
                                          "Its lines are marked in this colour along the bottom of the timeline"))
            name = label(ellipsize=Pango.EllipsizeMode.MIDDLE, hexpand=True, tooltip_text=path)
            name.set_markup("<b>{}</b>".format(GLib.markup_escape_text(os.path.basename(path))))
            head.append(name)
            head.append(icon_button("system-search-symbolic", "View these subtitles",
                                    lambda i=i: self._view_subtitles(i)))
            head.append(self._subtitle_menu(i))
            head.append(icon_button("window-close-symbolic", "Remove these subtitles",
                                    lambda i=i: self._remove_subtitles(i)))
            self.subs_list.append(head)
            g = self._grid(self.subs_list)
            codes = self.SUB_LANGS if lang in self.SUB_LANGS else self.SUB_LANGS + [lang]
            lang_dd = dropdown([language_name(k) for k in codes], codes.index(lang))
            lang_dd.set_list_factory(line_after_first_factory())
            entry = Gtk.Entry(text=title, placeholder_text=language_name(lang), hexpand=True,
                              tooltip_text="The track's name in players' subtitle menus. Empty: the language's.")
            lang_dd.connect("notify::selected", lambda d, _p, i=i, e=entry, codes=codes:
                            self._subtitle_language(i, codes[d.get_selected()], e))
            entry.connect("changed", lambda e, i=i: self._subtitle_name(i, e.get_text()))
            g.attach(label("Language"), 0, 0, 1, 1)
            g.attach(lang_dd, 1, 0, 1, 1)
            g.attach(label("Name"), 0, 1, 1, 1)
            g.attach(entry, 1, 1, 1, 1)
            check = Gtk.CheckButton(label="Make default subtitles", active=default,
                                    tooltip_text="Shown when the video plays, until the viewer picks other subtitles "
                                    "or turns them off. Only one track can be the default.")
            check.connect("toggled", lambda b, i=i: self._subtitle_default(i, b.get_active()))
            g.attach(check, 1, 2, 1, 1)
            info = label("", css="hint", wrap=True, wrap_mode=Pango.WrapMode.WORD_CHAR, max_width_chars=20)
            self.subs_list.append(info)
            now = label("", wrap=True, wrap_mode=Pango.WrapMode.WORD_CHAR, max_width_chars=20, width_chars=1,
                        valign=Gtk.Align.START, margin_start=6, margin_end=6, margin_top=4, margin_bottom=4)
            self.subs_list.append(self._preview_box(now))
            self.sub_rows.append((info, now))
        self._refresh_subtitles()

    PREVIEW_HEIGHT = 68  # the box of a line at the playhead (about 3 lines): a longer one scrolls in it

    def _preview_box(self, child):
        """ a box of its own for a line of subtitles: it wraps even with nothing to break at (a long word, or
        Chinese) and scrolls when it is long, so it never makes the side bar wider or jump in height """
        box = Gtk.ScrolledWindow(hscrollbar_policy=Gtk.PolicyType.NEVER, has_frame=True,
                                 min_content_height=self.PREVIEW_HEIGHT, max_content_height=self.PREVIEW_HEIGHT)
        box.set_child(child)
        return box

    def _subtitle_now(self):
        """ the line of the clip's default subtitles at the playhead (as a player shows them), or None """
        c = self.clip
        if c.is_image or c.removed:
            return None
        sub = next((sub for sub in c.subtitles if sub[3]), None)
        if sub is None:
            return None
        try:
            cues = read_srt(sub[0])
        except UserError:
            return None
        key = (sub[0], id(cues), c.trim_in, c.trim_out)
        if getattr(self, "_sub_cues", (None,))[0] != key:
            kept = clip_cues(c, cues)
            self._sub_cues = (key, kept, [s for s, e, text in kept])
        key, kept, starts = self._sub_cues
        t = self.position - (c.trim_in or 0.0)
        k = bisect.bisect_right(starts, t) - 1
        # (cues can overlap: the latest one started that hasn't ended)
        while k >= 0 and k >= bisect.bisect_right(starts, t) - 8:
            if kept[k][0] <= t < kept[k][1]:
                return kept[k][2]
            k -= 1
        return None

    def _refresh_subtitles(self):
        """ how many lines each subtitle file has (in the kept part), and the line it shows at the playhead;
        the summary in the Edit tab """
        c = self.clip
        self.view.queue_draw()  # (the line over the picture)
        self._update_subtitle_lanes()
        if c.is_image or self.subs_summary is None:
            return
        self.subs_summary.set_text(", ".join(subtitle_names(c)) or "None")
        t = self.position - (c.trim_in or 0.0)
        for (path, lang, title, default), (info, now) in zip(c.subtitles, self.sub_rows):
            try:
                cues = read_srt(path)
            except UserError as e:
                info.set_text(str(e))
                info.add_css_class("error-text")
                now.get_ancestor(Gtk.ScrolledWindow).set_visible(False)
                continue
            info.remove_css_class("error-text")
            kept = clip_cues(c, cues)
            info.set_text("{} line{}{}".format(len(cues), "" if len(cues) == 1 else "s", "" if len(kept) == len(cues)
                                               else ", {} in the kept part".format(len(kept))))
            line = next((text for s, e, text in kept if s <= t < e), None)
            now.get_ancestor(Gtk.ScrolledWindow).set_visible(True)
            if line is None:
                now.set_markup("<i>{}</i>".format("Nothing at the playhead"))
                now.add_css_class("hint")
            else:
                now.set_text(plain_subtitle(line))
                now.remove_css_class("hint")

    def _update_subtitle_lanes(self):
        """ the timeline shows each subtitle file's lines, in the Subtitles tab (made again only when a file,
        its name or which is the default changes: this is called as the playhead moves) """
        c = self.clip
        files = []
        if self.tab == "subtitles" and not c.is_image:
            for path, lang, title, default in c.subtitles[:Timeline.SUB_LANES]:
                try:
                    cues = read_srt(path)  # (kept from the last time, unless the file changed)
                except UserError:
                    cues = []
                files.append(((title or language_name(lang)) + (" (default)" if default else ""), cues))
        key = [(name, id(cues)) for name, cues in files]
        if key != getattr(self, "_lanes_key", None):
            self._lanes_key = key
            self.timeline.update(subs=files)

    def _subtitle_menu(self, i):
        """ the ⋯ menu of a subtitle file: Edit Text, Lay Out Lines (of a transcript or translation),
        Translate, Time to the Speech, and Save As… (one made here) or Show in Folder """
        path = self.clip.subtitles[i][0]
        meta = subtitle_meta(path)
        pop = Gtk.Popover()
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=2)
        items = [("Edit Text…", "Change its words or times", self._edit_subtitle_text)]
        if meta is not None and not meta.get("keep_text"):
            items.append(("Lay Out Lines…", "Lay its lines out again (line length, lines on screen…), and make "
                          "the word fixes", self._layout_subtitles))
        items.append(("Translate…", "Make subtitles in another language from these", self._translate_subtitles))
        if self.clip.audio_index is not None:
            items.append(("Time to the Speech…", "Move each subtitle to when its words are said",
                          self._retime_subtitles))
        if is_made_subtitles(path):  # (in RAM until the app closes: a copy can be kept)
            items.append(("Save As…", "Keep a copy of these subtitles (.srt): what is made here is only kept until "
                          "the app closes", self._save_subtitles_as))
        else:
            items.append(("Show in Folder", "Show the file in the file manager",
                          lambda i: show_in_folder(self.clip.subtitles[i][0], self.get_root())))
        for text, tip, fn in items:
            b = Gtk.Button(label=text, tooltip_text=tip, css_classes=["flat"])
            b.get_child().set_xalign(0.0)
            b.connect("clicked", lambda _b, fn=fn: (pop.popdown(), fn(i)))
            box.append(b)
        pop.set_child(box)
        mb = Gtk.MenuButton(icon_name="view-more-symbolic", tooltip_text="More", css_classes=["flat"],
                            valign=Gtk.Align.CENTER)
        mb.set_popover(pop)
        return mb

    # ----- the speech tools

    def _speech_busy(self):
        if self.clip.speech_job is not None:
            message_dialog(self.get_root(), "The speech tools are busy",
                           "Wait for them to finish with this clip, or cancel what they are doing.", kind="info")
            return True
        return False

    def _transcribe(self):
        if self._speech_busy():
            return
        transcribe_dialog(self.get_root(), self.clip, lambda req: self.app.start_speech(self.clip, req))

    def _translate_subtitles(self, i):
        if not self._speech_busy():
            translate_dialog(self.get_root(), self.clip, [self.clip.subtitles[i]],
                             lambda req: self.app.start_speech(self.clip, req))

    def _add_translation(self):
        """ Add Translation: of any of the clip's subtitle files (the default ones first) """
        subs = list(self.clip.subtitles)
        if subs and not self._speech_busy():
            first = next((k for k, sub in enumerate(subs) if sub[3]), 0)
            translate_dialog(self.get_root(), self.clip, subs, lambda req: self.app.start_speech(self.clip, req),
                             first)

    def _retime_subtitles(self, i):
        if not self._speech_busy():
            retime_dialog(self.get_root(), self.clip, self.clip.subtitles[i],
                          lambda req: self.app.start_speech(self.clip, req))

    def _layout_subtitles(self, i):
        path = self.clip.subtitles[i][0]
        layout_dialog(self.get_root(), path, lambda: (self._refresh_subtitles(), self.clip.emit(ClipEvent.EDIT)))

    def _view_subtitles(self, i):
        SubtitleTextWindow(self.get_root(), self.clip, self.clip.subtitles[i][0], None, position=lambda: self.position)

    def _save_subtitles_as(self, i):
        path, lang = self.clip.subtitles[i][:2]
        stem = os.path.splitext(os.path.basename(self.clip.path))[0]
        name = "{}.{}.srt".format(stem, two_letter(lang) or lang) if lang != UNKNOWN_LANGUAGE else stem + ".srt"

        def chosen(dest):
            if not dest:
                return
            try:
                shutil.copyfile(path, dest)
            except OSError as e:
                message_dialog(self.get_root(), "The subtitles weren't saved",
                               "{}: {}.".format(os.path.basename(dest), e.strerror or e))
        pick_save_path(self.get_root(), "Save Subtitles As", name, os.path.dirname(self.clip.path), chosen)

    def _view_side_by_side(self):
        SubtitlesSideBySide(self.get_root(), self.clip, lambda: self.position, self.seek)

    def _edit_subtitle_text(self, i):
        c = self.clip
        path = c.subtitles[i][0]

        def saved(new):
            if c.removed:
                return
            k = next((k for k, sub in enumerate(c.subtitles) if sub[0] == path), None)
            if k is not None and new != path:
                old = c.subtitles[k]
                c.subtitles = c.subtitles[:k] + ((new,) + tuple(old[1:]),) + c.subtitles[k + 1:]
            self._show_subtitles()
            c.emit(ClipEvent.EDIT)
        SubtitleTextWindow(self.get_root(), c, path, saved, position=lambda: self.position)

    def _update_speech_status(self):
        c = self.clip
        if c.is_image or not hasattr(self, "speech_box"):
            return
        working, failed = c.speech_state == 'working', c.speech_state == 'error'
        self.speech_box.set_visible(working or failed)
        self.transcribe_btn.set_sensitive(not working and c.audio_index is not None)
        self.translate_btn.set_sensitive(not working)
        if c.audio_index is None:
            self.transcribe_btn.set_tooltip_text("This video has no sound.")
        self.speech_bar.set_visible(working)
        self.speech_cancel.set_label("Cancel" if working else "Dismiss")
        self.speech_details.set_visible(failed and bool(c.speech_error and c.speech_error.details))
        if working:
            self.speech_label.remove_css_class("error-text")
            # (what is being done, how far; then which device does it, when the speech worker says: _w_with_note)
            step, _, note = (c.speech_text or "Working…").partition("\t")
            self.speech_label.set_text("{} {:.0%}".format(step, c.speech_progress) + ("\n" + note if note else ""))
            self.speech_bar.set_fraction(c.speech_progress)
        elif failed:
            self.speech_label.add_css_class("error-text")
            self.speech_label.set_text(str(c.speech_error))

    def _speech_error_details(self):
        e = self.clip.speech_error
        if e is not None:
            message_dialog(self.get_root(), "The speech tools failed", str(e), e.details)

    def _pick_subtitles(self):
        pick_files(self.get_root(), "Add Subtitles", "Subtitles (.srt)", ["*.srt", "*.SRT", "*.Srt"],
                   self.add_subtitles, start=os.path.dirname(self.clip.path))

    def add_subtitles(self, paths):
        """ add subtitle files to the clip (their language guessed from their names); a file that can't be
        read is told about, one already there left as it is. The first file a clip gets is its default. """
        c = self.clip
        if c.removed or c.is_image:
            return
        have = {sub[0] for sub in c.subtitles}
        added, problems = [], []
        for path in paths:
            path = os.path.abspath(path)
            if path in have:
                continue
            try:
                read_srt(path)
            except UserError as e:
                problems.append(str(e))
                continue
            added.append((path, guess_language(path), "", not c.subtitles and not added))
            have.add(path)
        if added:
            c.subtitles = c.subtitles + tuple(added)
            self._show_subtitles()
            self.clip.emit(ClipEvent.EDIT)  # (not _changed: only the join uses subtitles, nothing to redo)
        if problems:
            message_dialog(self.get_root(), "Some files weren't added" if added else "Couldn't add the subtitles",
                           "\n\n".join(problems))


    def _remove_subtitles(self, i):
        c = self.clip
        c.subtitles = c.subtitles[:i] + c.subtitles[i + 1:]
        self._show_subtitles()
        self.clip.emit(ClipEvent.EDIT)

    def _subtitle_default(self, i, on):
        """ Make default subtitles: on for this file turns it off for the others (one default) """
        c = self.clip
        if c.subtitles[i][3] == on:
            return
        c.subtitles = tuple((path, lang, title, on if k == i else default and not on)
                            for k, (path, lang, title, default) in enumerate(c.subtitles))
        if on:
            self._show_subtitles()  # (the others' boxes unchecked)
        self.clip.emit(ClipEvent.EDIT)

    def _subtitle_language(self, i, code, entry):
        c = self.clip
        path, lang, title, default = c.subtitles[i]
        if code != lang:
            c.subtitles = c.subtitles[:i] + ((path, code, title, default),) + c.subtitles[i + 1:]
            entry.set_placeholder_text(language_name(code))
            self._refresh_subtitles()
            self.clip.emit(ClipEvent.EDIT)

    def _subtitle_name(self, i, text):
        c = self.clip
        path, lang, title, default = c.subtitles[i]
        if text != title:
            c.subtitles = c.subtitles[:i] + ((path, lang, text, default),) + c.subtitles[i + 1:]
            self._refresh_subtitles()
            self.clip.emit(ClipEvent.EDIT)

    # ----- keeping the widgets in step with the clip

    def _sync_from_clip(self):
        c = self.clip
        with self.updating:
            crop = c.crop or (0, 0, c.vw, c.vh)
            x, y, w, h = crop
            for s, v in zip(self.crop_spins, (x, c.vw - x - w, y, c.vh - y - h)):
                s.set_value(v)
            dw, dh = c.display_size
            self.crop_result.set_text("Crop to\n{} × {}{}".format(w, h, "" if c.vsar == 1 else
                                                                "\nshown as {} × {}".format(dw, dh)))
            self.crop_reset.set_sensitive(crop != (0, 0, c.vw, c.vh))
            self.view.set_crop(crop if self.tab != "split" else None)
            self._update_fit()
            self.mute_switch.set_active(c.muted)
            if not c.is_image:
                self.trim_in_spin.set_value(c.trim_in)
                self.trim_out_spin.set_value(self._out())
                self.trim_reset.set_sensitive(c.trim_in > 0 or c.trim_out is not None)
                self._show_trim_length()
                self._refresh_subtitles()  # (a trim changes the lines kept)
                st = c.stab
                on, follow = st['enabled'], st['mode'] == 'follow'
                self.purpose_btns[st['mode']].set_active(True)
                can = self.caps.can_follow if follow else self.caps.stab_method is not None
                if follow:
                    self.stab_btn.set_label("Stop Following" if on else "Start Following")
                    self.stab_btn.set_tooltip_text(
                        "Use the clip as recorded, not following the object" if on else
                        "Keep the object marked in the middle of the picture" if track_marks(c) else
                        "Mark the object first: drag a box around it on the picture")
                else:
                    self.stab_btn.set_label("Stop Stabilizing" if on else "Stabilize Clip")
                    self.stab_btn.set_tooltip_text("Use the clip as recorded, not stabilized" if on else
                                                   "Steady the camera in this clip, with the settings below")
                self.stab_btn.set_sensitive(can)
                if on:
                    self.stab_btn.remove_css_class("suggested-action")
                else:
                    self.stab_btn.add_css_class("suggested-action")
                for lab, w, purposes in self.stab_rows:
                    lab.set_visible(st['mode'] in purposes)
                    w.set_visible(st['mode'] in purposes)
                    w.set_sensitive(can)
                self.steady_about.set_visible(not follow and self.caps.stab_method != "vidstab")
                self.follow_box.set_visible(follow)
                self.mark_btn.set_sensitive(self.caps.can_follow)
                self.mark_btn.set_active(self.marking)
                self.clear_marks_btn.set_sensitive(bool(st['track']))
                moved = "following the object" if follow else "stabilized"
                self.preview_btns["stabilized"].set_label("Followed" if follow else "Stabilized")
                self.preview_btns["compare"].set_tooltip_text(
                    "The clip as recorded at the left, {} at the right (with the crop)".format(moved))
                self.view.compare_caption = "Followed" if follow else "Stabilized"
                self._show_marks()
                self._apply_mode()
                self._update_stab_status()
            self.timeline.update(duration=c.duration, trim_in=c.trim_in, trim_out=c.trim_out, position=self.position,
                                 aspect=c.vw * float(c.vsar) / c.vh, strip=c.strip,
                                 fps=float(c.fps or 30))
            self._update_time()

    def _update_stab_status(self):
        c = self.clip
        if c.stab['mode'] == 'follow':
            self._update_follow_status()
            return
        bar_visible = False
        if self.caps.stab_method is None:
            text = "Not available in this ffmpeg."
        elif not c.stab_on:
            text = "Not stabilized."
        elif c.stab_state == 'analyzing':
            text = "Analyzing camera motion…"
            bar_visible = True
            self.stab_bar.set_fraction(c.stab_progress)
        elif c.stab_state == 'error':
            text = "Analysis failed: {}".format(c.stab_error)
        elif self.live_stab():  # (working out how to move the frames takes a moment: no bar)
            if c.stab_state != 'ready':
                text = ""
            elif c.proxy_state == 'error':
                text = "The stabilized view failed; see the log."
            elif not self.stab_shown():
                text = "Clip stabilized. Shown as recorded: see Preview below."
            else:
                text = "Clip stabilized{}.".format(
                    "" if c.stab['edges'] == 'black' else " (shown with black edges: the saved video fills "
                    "them with earlier frames)")
        elif self.stab_shown() and c.proxy_state == 'rendering':
            text = "Making the stabilized preview…"
            bar_visible = True
            self.stab_bar.set_fraction(c.proxy_progress)
        elif c.stab_state == 'ready':
            text = ("Clip stabilized (shown at a lower resolution)." if self.stab_shown()
                    else "Clip stabilized. Shown as recorded: see Preview below.")
        else:
            text = ""
        self.stab_status.set_text(text)
        self.stab_bar.set_visible(bar_visible)
        # in the Edit tab, without the bar
        if self.caps.stab_method is None:
            summary = "Not available in this ffmpeg: see the Stabilize tab."
        elif not c.stab_on:
            summary = "Steady a shaky camera: smooth its path and move each frame to match."
        elif bar_visible:
            summary = "{} {}%".format(text, int(100 * (c.stab_progress if c.stab_state == 'analyzing'
                                                       else c.proxy_progress)))
        else:
            summary = "Stabilized." if c.stab_state == 'ready' else text or "Stabilized."
        self.stab_summary.set_text(summary)
        if self.live_stab():
            # on the picture until it can be shown stabilized
            msg = None
            if self.stab_shown() and c.stab_on and self._stab_moves() is None:
                msg = ("Analyzing camera motion… {}%".format(int(c.stab_progress * 100))
                       if c.stab_state == 'analyzing' else "Stabilization failed; see the log."
                       if c.stab_state == 'error' or c.proxy_state == 'error' else "Working out the stabilization…")
            if msg is not None:
                self.view.set_message(msg)
            elif self.stab_message is not None and self.view.message == self.stab_message:
                self.view.set_message("")
            self.stab_message = msg
        elif self.stab_shown() and c.proxy_state != 'ready':
            self.view.set_message(
                "Analyzing camera motion… {}%".format(int(c.stab_progress * 100)) if c.stab_state == 'analyzing'
                else "Preparing stabilized preview… {}%".format(int(c.proxy_progress * 100))
                if c.proxy_state == 'rendering' else "Stabilized preview failed; see the log."
                if c.proxy_state == 'error' or c.stab_state == 'error' else self.view.message)

    def _update_follow_status(self):
        """ _update_stab_status, following an object: how it goes, in the Stabilize and Edit tabs and on the
        picture (until it can be shown following it) """
        c = self.clip
        problem = self.caps.follow_problem() if self.caps.tracker_checked else None
        marks = track_marks(c)
        bar = None
        hint = ""
        dl = self.app.opencv
        if problem and dl is not None and dl['job'] is not None:
            text = summary = "Downloading OpenCV… {}%".format(int(dl['fraction'] * 100))
            bar, hint = dl['fraction'], dl['text'] or ""
        elif problem:
            text, hint = problem.split("\n", 1) if "\n" in problem else (problem, "")
            summary = "Following an object isn't available: see the Stabilize tab."
            if self.caps.can_download_opencv():
                hint = "Download OpenCV gets it, once (about 90 MB, kept in {} with the other downloaded tools)." \
                       "{}".format(short_dir(speech_dir()), " " + hint.replace("To fix this, install it",
                                                                                 "Or install it yourself", 1) if hint else "")
                if dl is not None and dl['error'] is not None:
                    hint = "Downloading it failed: {}\n\n{}".format(dl['error'], hint)
        elif self.marking:
            text = "Drag a box around the object on the picture (Esc: stop marking)."
            summary = text
        elif not marks:
            text = ("Mark the object to follow: Mark Object (M), then drag a box around it on the picture."
                    if not c.stab['track'] else "No mark is in the kept part of the clip: mark the object there.")
            summary = "Follow an object: keep it in the middle of the picture."
        elif not c.stab_on:
            text = "Not following the object."
            summary = "Follow an object: keep it in the middle of the picture."
        elif c.stab_state == 'analyzing':
            text = "Tracking the object…"
            bar = c.stab_progress
            summary = "{} {}%".format(text, int(100 * bar))
        elif c.stab_state == 'error':
            text = "Tracking failed: {}".format(c.stab_error)
            summary = "Following the object failed: see the Stabilize tab."
        elif c.proxy_state == 'error':
            text = summary = "Following the object failed; see the log."
        elif self._stab_moves() is None or c.stab_state != 'ready':
            text = summary = "Working out how to follow the object…"
        else:
            lost = len(self.lost_spans)
            text = "Following the object{}.".format(
                "" if not lost else ": lost in {} place{} (red on the timeline). Mark it again there".format(
                    lost, "" if lost == 1 else "s"))
            if not self.stab_shown():
                text += " Shown as recorded: see Preview below."
            summary = "Following an object."
        self.stab_status.set_text(text)
        self.stab_bar.set_visible(bar is not None)
        if bar is not None:
            self.stab_bar.set_fraction(bar)
        self.follow_hint.set_text(hint)
        self.follow_hint.set_visible(bool(hint))
        downloading = dl is not None and dl['job'] is not None
        self.opencv_btn.set_visible(bool(problem) and self.caps.can_download_opencv() and not downloading)
        self.opencv_btn.set_label("Try Again" if dl is not None and dl['error'] is not None else "Download OpenCV")
        self.stab_summary.set_text(summary)
        msg = None
        if self.stab_shown() and c.stab_on and self._stab_moves() is None and not problem:
            msg = ("Tracking the object… {}%".format(int(c.stab_progress * 100)) if c.stab_state == 'analyzing'
                   else "Following the object failed; see the Stabilize tab."
                   if c.stab_state == 'error' or c.proxy_state == 'error' else "Working out how to follow it…")
        if msg is not None:
            self.view.set_message(msg)
        elif self.stab_message is not None and self.view.message == self.stab_message:
            self.view.set_message("")
        self.stab_message = msg

    def _on_clip_event(self, clip, what):
        if what is ClipEvent.SPEECH:
            self._update_speech_status()
            if clip.speech_state != 'working' and hasattr(self, "subs_list"):
                self._show_subtitles()
            return
        if what is ClipEvent.STRIP:
            self.timeline.update(strip=clip.strip)
        elif what is ClipEvent.STAB:
            if not self.clip.is_image:
                self._update_stab_status()
            if self.stab_shown():
                self._ensure_proxy()
        elif what is ClipEvent.PROXY:
            self._track_changed()
            self._update_stab_status()
            if self.live_stab():
                self.view.queue_draw()  # (the frames are moved as they are drawn)
            elif self.stab_shown() and clip.proxy_state == 'ready':
                self.player.release()
                self.stills.request(force=True)
        elif (what is ClipEvent.THUMB and clip.is_image and self.view.texture is None
              and self.view.paintable is None and not self.view.shown_any and clip.thumb_fits()):
            # only a picture's (a video's is of another time than the playhead's), and only while nothing
            # has been shown yet: later, the view is empty only for a moment
            self.view.set_texture(clip.thumb)

    def _changed(self):
        self.clip.emit(ClipEvent.EDIT)
        if self.clip.following:
            self._schedule_stab()  # (following an object, the moves go by the crop and the turn too)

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
        c.drop_strip()  # the filmstrip is made again, turned or mirrored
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
        snap = clip.snapshot()

        def work(job):
            try:
                found, err = detect_crop(caps, snap, job), None
            except UserError as e:
                found, err = None, e
            idle(done, found, err)

        def done(found, err):
            self.detect_btn.set_sensitive(True)
            self.detect_btn.set_label("Auto-Crop")
            if err:
                message_dialog(self.main, "Couldn't look for borders", str(err), err.details)
            elif clip.orient != snap.orient or self.main.panel is not self:
                pass  # turned, or closed, meanwhile: the borders found are of another picture
            elif not found or found == (0, 0, clip.vw, clip.vh):
                message_dialog(self.main, "No borders found", "The picture already fills the whole frame.",
                               kind="info")
            else:
                self.set_crop(found)
        self.app.light.submit(work, priority=0, name="cropdetect")

    # ----- trim

    def _out(self):
        return self.clip.trim_out if self.clip.trim_out is not None else self.clip.duration

    def _frame_times(self):
        """ (fps, the clip's FrameTable, or None while it is read): what its time boxes go by """
        c = self.clip
        table = None if c.is_image else frame_table(self.caps, c.path, c.video_index, self._frame_times_read)
        return float(c.fps or 30), table

    def _frame_times_read(self, table):
        if table is not None and self.get_parent() is not None:  # (not when another clip's panel is shown)
            self.units_changed()

    def units_changed(self):
        """ times are to be shown the other way (the title bar's Time / Frames switch), or the frames' times
        have been read: show them again """
        self._show_unit_labels()
        for box in (getattr(self, name, None) for name in ("trim_in_spin", "trim_out_spin", "image_dur")):
            if box is not None:
                box.refresh()
        if not self.clip.is_image:
            self._show_trim_length()
        self._update_time()
        if self.split_tab is not None:
            self.split_tab.units_changed()

    def _show_unit_labels(self):
        if self.clip.is_image:
            self.image_dur_label.set_text("Frames" if Units.frames else "Seconds")
        else:
            self.trim_units.set_text("in frames" if Units.frames else "in seconds")

    def _show_trim_length(self):
        c = self.clip
        if Units.frames:
            fps, table = self._frame_times()
            n = frame_at(self._out(), fps, table) - frame_at(c.trim_in, fps, table)
            self.trim_label.set_text("Clip length {} frames ({})".format(n, fmt_time(c.effective_duration)))
        else:
            self.trim_label.set_text("Clip length {}".format(fmt_time(c.effective_duration)))

    def _trim_typing(self, t, text):
        """ while a time is typed in Start or End: what it will be, under them """
        if text is None:
            self._show_trim_length()
        elif t is None:
            self.trim_label.set_text("Type seconds (12.5), m:ss (1:05.5) or a frame (300f)" if text.strip() else "")
        else:
            fps, table = self._frame_times()
            self.trim_label.set_text("= {} · frame {}".format(fmt_time(t), frame_at(t, fps, table)))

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

    def _stab_toggle(self):
        """ Stabilize Clip / Stop Stabilizing (Follow Object / Stop Following): stabilized, the clip is shown
        so. Following an object that isn't marked yet, the next box drawn on the picture marks it. """
        c = self.clip
        on = not c.stab['enabled']
        if on and c.stab['mode'] == 'follow' and not track_marks(c):
            self.set_marking(True)
            return
        self.clip.stab['enabled'] = on
        if on and self.main.stab_preview == "original":
            self.main.stab_preview = "stabilized"  # (to see what it does)
        self._stab_changed()

    def _stab_changed(self):
        if self.updating:
            return
        c = self.clip
        st = c.stab
        st['smoothing'] = int(self.smooth_spin.get_value())
        st['zoom_mode'] = self.zoom_modes[self.zoom_dd.get_selected()]
        st['zoom'] = int(self.extra_zoom.get_value())
        st['edges'] = 'keep' if self.edges_dd.get_selected() == 0 else 'black'
        st['shakiness'] = int(self.shaky_spin.get_value())
        st['accuracy'] = int(self.accuracy_spin.get_value())
        st['follow_smoothing'] = int(self.follow_smooth_spin.get_value())
        st['follow_hold'] = int(self.hold_spin.get_value())
        st['follow_zoom'] = self.follow_zooms[self.follow_zoom_dd.get_selected()]
        self._sync_from_clip()
        self._changed()
        self._schedule_stab()

    def _schedule_stab(self):
        """ wait until the values stop changing before starting new work """
        if self.stab_timer:
            GLib.source_remove(self.stab_timer)
        self.stab_timer = GLib.timeout_add(300, self._stab_settled)

    def _stab_settled(self):
        self.stab_timer = None
        c = self.clip
        if c.stab_on:
            self.app.request_stab(c, priority=1)
            if self.stab_shown():
                self._ensure_proxy()
        else:
            self.app.cancel_stab(c)
        return False

    def _ensure_proxy(self):
        """ make sure the stabilized preview exists or is on its way """
        self.app.request_proxy(self.clip)
        if self.clip.proxy_state != 'ready' and self.player.playing_preview:
            self.player.release()  # it was playing an out-of-date preview
        self._update_stab_status()

    def stab_shown(self):
        """ is the picture shown stabilized (alone, or beside the clip as recorded)? """
        return self.mode != "original"

    def _preview_picked(self, key):
        if self.updating:
            return
        self.main.stab_preview = key
        self._apply_mode()

    def _apply_mode(self):
        """ show a stabilized clip stabilized; in the Stabilize tab, as its Preview section says: as recorded,
        stabilized, or both side by side. The other tabs show it stabilized only with vid.stab (the clip's own
        frames, moved): deshake's is a small video of the kept part only, too coarse to crop or split on. """
        c = self.clip
        on = c.stab_on and self.caps.stab_method is not None
        mode = "original"
        if on and self.tab == "stabilize":
            mode = self.main.stab_preview
            if mode == "compare" and not self.live_stab():
                mode = "stabilized"  # (deshake's small stabilized video can't play beside the clip)
        elif on and self.live_stab():
            mode = "stabilized"
        if self.marking:  # the object is marked on the frame as recorded
            mode = "original"
        self.set_mode(mode)
        if c.is_image:
            return
        with self.updating:
            self.preview_btns[mode].set_active(True)
        btns = self.preview_btns
        btns["stabilized"].set_sensitive(on and not self.marking)
        btns["compare"].set_sensitive(on and self.live_stab() and not self.marking)
        follow = c.stab['mode'] == 'follow'
        moved = "following the object" if follow else "stabilized"
        why = ("Not while marking the object" if self.marking and on else
               "Not available in this ffmpeg" if self.caps.stab_method is None else
               ("Follow the object first" if follow else "Stabilize the clip first") if not on else
               "Not with ffmpeg's deshake filter (this ffmpeg has no vid.stab)")
        btns["stabilized"].set_tooltip_text("Show the clip " + moved if btns["stabilized"].get_sensitive() else why)
        btns["compare"].set_tooltip_text("The clip as recorded at the left, {} at the right (with the crop)"
                                         .format(moved) if btns["compare"].get_sensitive() else why)

    def set_mode(self, mode):
        """ "original", "stabilized", or "compare" (both side by side) """
        if mode == self.mode:
            return
        self.mode = mode
        self.view.compare = mode == "compare"
        self.view.queue_draw()
        if self.live_stab():  # the same frames, only drawn moved: playing and the still carry on
            if mode != "original":
                self._ensure_proxy()
            else:
                self._update_stab_status()
            return
        self.player.release()
        if mode != "original":
            self._ensure_proxy()
        self.view.set_message("" if mode == "original" else self.view.message)
        self.stills.request(force=True)

    # ----- audio

    def _mute_changed(self):
        if self.updating:
            return
        self.clip.muted = self.mute_switch.get_active()
        self.update_mute()
        self._changed()

    # ----- position, frames and playback

    def _update_time(self):
        """ where the playhead is in the kept part, and how long that is; where it is in the whole video
        when hovered, if trimmed """
        c = self.clip
        if Units.frames and not c.is_image:
            fps, table = self._frame_times()
            total = len(table) if table is not None else frame_at(c.duration, fps)
            k, k0 = frame_at(self.position, fps, table), frame_at(c.trim_in, fps, table)
            shown = "frame {} / {}".format(k - k0, frame_at(self._out(), fps, table) - k0)
            whole = "frame {} / {}".format(k, total)
        else:
            shown = "{} / {}".format(fmt_time(max(0.0, self.position - c.trim_in)), fmt_time(c.effective_duration))
            whole = "{} / {}".format(fmt_time(self.position), fmt_time(c.duration))
        self.time_label.set_text(shown)
        if self.split_tab is not None and self.tab == "split":
            self.split_tab.playhead_moved()  # (its frames view shades the side the playhead is on)
        if self.tab == "subtitles":
            self._refresh_subtitles()  # (the line at the playhead)
        trimmed = not c.is_image and (c.trim_in > 0 or c.trim_out is not None)
        self.time_label.set_tooltip_text("In the whole video: " + whole if trimmed else None)

    def _on_timeline(self, t, final):
        self.seek(t)

    def _on_scrub_preview(self, t, x, handle=None):
        """ show (or hide, when t is None) the frame at t enlarged, between strips of frames from the
        3 s before and after it. Frames cut off by the trim are striped, unless they are a trim handle's
        (`handle`): there both sides of the cut are what is being looked at. """
        c = self.clip
        if t is None or c.is_image:
            self.preview_at = None
            self.middle_frames.forget()
            self.side_frames.forget()
            self.scrub_preview.hide()
            return
        self.preview_at = (t, x, handle)
        end = max(0.0, c.duration - 0.05)
        out = self._out()
        if Units.frames:
            self._frames_preview(t, x, handle, out)
            return

        # until a frame comes it is a checkerboard: a nearby filmstrip picture would be the wrong frame
        mkey = round(min(t, end) * 10) / 10
        middle = self.middle_frames.get(mkey) or self.side_frames.get(mkey)
        mcut = not c.trim_in <= t <= out
        caption = fmt_time(t) + (" \u00b7 cut" if mcut else "")
        # the strip frames sit on a half-second grid, so small pointer moves reuse them
        n = ScrubPreview.SIDE
        step = ScrubPreview.SPAN / n
        g = round(t * 2) / 2
        wanted = []

        def slot(tt):
            if tt < -0.01 or tt > c.duration + 0.01:
                return False, False
            key = round(min(max(tt, 0.0), end) * 10) / 10
            texture = self.side_frames.get(key)
            if texture is None:
                wanted.append(key)
            return texture, not c.trim_in - 0.01 <= tt <= out + 0.01

        before = [slot(g - k * step) for k in range(n, 0, -1)]
        after = [slot(g + k * step) for k in range(1, n + 1)]
        self.scrub_preview.show_at(x, c.vw * float(c.vsar) / c.vh, (middle, caption, mcut), before, after,
                                   hatch=handle is None)

        self.middle_frames.request([(mkey, mkey)], self._preview_fetcher(ScrubPreview.MIDDLE_PX),
                                   self._preview_ready)
        wanted.sort(key=lambda k: abs(k - t))  # the nearest first
        if wanted:
            self.side_frames.request([(k, k) for k in wanted], self._preview_fetcher(ScrubPreview.SIDE_PX),
                                     self._preview_ready)
        else:
            self.side_frames.forget()

    def _frames_preview(self, t, x, handle, out):
        """ the hover preview in Frames mode: the very frame at t (the one a click there shows), numbered as
        the time boxes number it, between the three frames right before it and the three right after """
        c = self.clip
        fps, table = self._frame_times()
        total = len(table) if table is not None and len(table) else max(1, frame_at(c.duration, fps))
        k = min(frame_at(t, fps, table), total - 1)
        wanted = []

        def frame(j, cache):
            """ (texture, cut out?) of frame j; its key in the caches, and where to seek for it """
            key = ("frame", j)
            seek = table.seek_time(j) if table is not None and len(table) else max(0.0, (j - 0.5) / fps)
            start = frame_start(j, fps, table)
            texture = cache.get(key)
            if texture is None and cache is self.side_frames:
                wanted.append((key, seek))
            return texture, not c.trim_in - 1e-6 <= start <= out + 1e-6, key, seek

        tex, mcut, mkey, mseek = frame(k, self.middle_frames)
        middle = tex or self.side_frames.get(mkey)
        caption = "frame {}".format(k) + (" \u00b7 cut" if mcut else "")
        n = ScrubPreview.SIDE
        before = [frame(j, self.side_frames)[:2] if j >= 0 else (False, False) for j in range(k - n, k)]
        after = [frame(j, self.side_frames)[:2] if j < total else (False, False) for j in range(k + 1, k + n + 1)]
        self.scrub_preview.show_at(x, c.vw * float(c.vsar) / c.vh, (middle, caption, mcut), before, after,
                                   hatch=handle is None)
        self.middle_frames.request([(mkey, mseek)], self._preview_fetcher(ScrubPreview.MIDDLE_PX),
                                   self._preview_ready)
        if wanted:
            wanted.sort(key=lambda w: abs(w[0][1] - k))  # the nearest first
            self.side_frames.request(wanted, self._preview_fetcher(ScrubPreview.SIDE_PX), self._preview_ready)
        else:
            self.side_frames.forget()

    def _preview_fetcher(self, th):
        """ fetch_one for the preview's FrameCaches: the frame at t, th pixels high """
        caps, snap = self.caps, self.clip.snapshot()
        tw = max(2, int(th * snap.vw * float(snap.vsar) / snap.vh))

        def fetch_one(job, t):
            return tw, th, extract_rgb(caps, snap.path, snap.video_index, t, tw, th, job, orient=snap.orient,
                                       color=snap.color)
        return fetch_one

    def _preview_ready(self, key, tex):
        if self.preview_at is not None:
            self._on_scrub_preview(*self.preview_at)

    def step(self, frames):
        """ to the frame `frames` frames on (back when < 0): its exact time once the frames' times are known """
        t = self.stills.step_target(frames)
        self.seek(t if t is not None else self.position + frames / float(self.clip.fps or 30))

    def _trim_frame_step(self, t, n):
        """ for a trim handle: the time n frames on from the frame at t (the end of the clip past the last
        one), or None while the times of the clip's frames aren't known """
        c = self.clip
        table = None if c.is_image else frame_table(self.caps, c.path, c.video_index)
        if table is None:
            return None
        k = min(max(table.at(t) + n, 0), len(table))
        return table.times[k] if k < len(table) else c.duration

    def _kept_bounds(self):
        """ where the playhead can be: in the kept part, up to its last frame. (The frame shown at a time is the
        first one from there on, as an accurate seek gives, so a time just before the end of the kept part
        would show the frame after it.) That frame's exact time once the times of the frames are known;
        until then, a frame's length before the end. """
        c = self.clip
        end = min(self._out(), c.duration)
        if c.is_image:
            return c.trim_in, max(c.trim_in, end - 0.001)
        table = frame_table(self.caps, c.path, c.video_index)
        k = table.at(end) - 1 if table is not None else -1
        last = table.times[k] if k >= 0 else end - 1 / float(c.fps or 30)
        return c.trim_in, max(c.trim_in, last)

    def seek(self, t):
        c = self.clip
        lo, hi = self._kept_bounds()
        self.position = min(max(lo, t), hi)
        self.timeline.update(position=self.position)
        self._update_time()
        if not self.player.seek(self.position):  # (ffmpeg's frames stop: moving the playhead pauses them)
            self.stills.moved()

    def _outside_kept_part(self):
        return self.preview_video() and not (self.clip.trim_in <= self.position <= self._out())

    def update_outside_message(self):
        self.view.set_message("Outside the kept part: the stabilized preview only covers the trimmed clip"
                              if self._outside_kept_part() else "")

    # ----- what the player and the stills use

    def live_stab(self):
        """ is the stabilized view the clip's own frames, moved as they are drawn (vid.stab), rather than a
        small stabilized video made of it (deshake)? """
        return self.caps.stab_method == "vidstab"

    def preview_video(self):
        """ is a small stabilized video shown and played, rather than the clip? """
        return self.stab_shown() and not self.live_stab()

    def _stab_moves(self):
        """ how vid.stab moves each frame, for the stabilized view (None while not known) """
        p = self.clip.proxy
        return p if p and p.get('live') else None

    def _stab_move(self):
        """ for the view (FrameView.stab_at): how to move the picture in it, to show it stabilized. Its frame
        is the one playing, or the still's. vid.stab takes the picture at p (from the frame's middle) from
        zoom * turn(angle) p - (x, y), so moves it by (x, y), then turns it by -angle and enlarges it by 1 / zoom.
        That is the frame as recorded; the view's picture is turned and mirrored, so the move is too. """
        c = self.clip
        if not self.stab_shown() or not c.stab_on or not self.live_stab():
            return None
        p = self._stab_moves()
        if p is None:
            return None
        moves = p['live']
        k = self._shown_index(p['start'])
        if k is None or not 0 <= k < len(moves):
            return None  # outside the kept part, which is all that was analysed: shown as it is
        x, y, a, z = moves[k]
        turn, mirror = c.orient
        r = math.radians(turn)
        sar = float(c.sar)
        ux, uy = x * sar, y  # in square pixels
        dx, dy = ux * math.cos(r) - uy * math.sin(r), ux * math.sin(r) + uy * math.cos(r)
        if mirror:
            dx = -dx
        sw, sh = rotated_size(c.width * sar, c.height, c.rotate)
        return dx / sw, dy / sh, math.degrees(a if mirror else -a), 1.0 / max(0.05, 1.0 - z / 100.0)

    def _shown_frame(self):
        """ the number of the frame in the view, from the clip's first (None: not known) """
        v = self.view
        fps, table = self._frame_times()
        if v.paintable is not None and v.paintable.get_intrinsic_width() > 0:
            # it plays the clip itself: its time is the clip's, and may be a little past the frame's start, so
            # the frame is the last one starting by then
            t = v.paintable.get_timestamp() / 1e6
            if table is not None and len(table):
                return max(0, bisect.bisect_right(table.times, t + 1e-4) - 1)
            return max(0, int(math.floor(t * fps + 1e-3)))
        t = self.stills.shown_pos
        # a still is of the playhead's time, which needn't be a frame's start: it shows the first frame from
        # there on, as an accurate seek gives (StillFrames)
        return None if t is None else frame_at(t, fps, table)

    def _shown_index(self, start):
        """ the frame in the view, counted from the first one from `start` on (as the moves and the track
        are): None when not known """
        k = self._shown_frame()
        if k is None:
            return None
        fps, table = self._frame_times()
        return k - frame_at(start, fps, table)

    def _shown_start(self):
        """ when the frame in the view starts: the time a mark of the object on it is kept at (None: not known) """
        k = self._shown_frame()
        if k is None:
            return None
        fps, table = self._frame_times()
        return round(frame_start(k, fps, table, self.clip.duration), 6)

    # ----- following an object

    def _purpose_picked(self, key):
        """ Steady Camera or Follow Object, picked """
        c = self.clip
        if self.updating or c.stab['mode'] == key:
            return
        self._set_purpose(key)
        if key == 'follow' and not track_marks(c) and self.caps.can_follow:
            self.set_marking(True)  # (the first thing to do)
        elif key != 'follow':
            self.set_marking(False)
        self._stab_changed()
        self._update_track_marks()

    def _set_purpose(self, key):
        """ steady the camera or follow an object: the work and the moves for the other are dropped. Following
        starts with the first mark of the object (_marked); a clip with none isn't stabilized meanwhile. """
        c = self.clip
        c.stab['mode'] = key
        if key == 'follow' and not track_marks(c):
            c.stab['enabled'] = False
        self.app.cancel_stab(c)
        self.app.drop_proxy(c)
        c.stab_state = 'off'
        self.lost_spans = []
        c.emit(ClipEvent.EDIT)  # (the list's row tells how it is stabilized)

    def set_marking(self, on):
        """ start (or stop) marking the object to follow: a box drawn on the picture (as recorded, in the
        Stabilize tab) marks it on that frame """
        on = bool(on) and self.caps.can_follow and not self.clip.is_image
        if on == self.marking:
            if hasattr(self, "mark_btn") and self.mark_btn.get_active() != on:
                with self.updating:
                    self.mark_btn.set_active(on)
            return
        if on:
            self.pause()
            if self.tab != "stabilize":
                self.set_tab("stabilize")
            if self.clip.stab['mode'] != 'follow':
                with self.updating:
                    self.purpose_btns['follow'].set_active(True)
                self._set_purpose('follow')
        self.marking = on
        self.view.marking = on
        self.view.mark_drag = None
        self.view.editable = not on and self.tab != "split"  # (the crop's handles would be in the way)
        if not on:
            self.view.set_cursor_from_name("default")
        self._sync_from_clip()

    def _marked(self, x0, y0, x1, y1):
        """ a box was drawn around the object (FrameView.on_mark; in the picture's pixels): it marks it on the
        frame shown, replacing a mark there. The clip then follows it (it is tracked from here on). """
        c = self.clip
        t = self._shown_start()
        start, length = clip_range(c)
        if t is None or t < start - 1e-6 or (length is not None and t >= start + length - 1e-6):
            self.view.set_message("Mark the object on a frame in the kept part of the clip.")  # (as track_marks)
            return
        box = shown_to_box(x0, y0, x1, y1, follow_geometry(c))
        if box[2] < 0.004 or box[3] < 0.004:
            return
        c.stab['track'] = tuple(sorted([m for m in c.stab['track'] if abs(m[0] - t) > 1e-4] + [(t,) + box]))
        c.stab['mode'], c.stab['enabled'] = 'follow', True
        if self.main.stab_preview == "original":
            self.main.stab_preview = "stabilized"  # (to see it followed)
        self.set_marking(False)
        self._stab_changed()
        self._update_track_marks()

    def _remove_mark(self, t):
        c = self.clip
        c.stab['track'] = tuple(m for m in c.stab['track'] if abs(m[0] - t) > 1e-6)
        self._marks_changed()

    def _clear_marks(self):
        self.clip.stab['track'] = ()
        self._marks_changed()

    def _marks_changed(self):
        """ a mark was removed: follow the object by the others, or (none left in the kept part) stop """
        c = self.clip
        if not track_marks(c):
            c.stab['enabled'] = False
            self.app.cancel_stab(c)
            self.app.drop_proxy(c)
            c.stab_state = 'off'
            self.lost_spans = []
        self._stab_changed()
        self._update_track_marks()

    def _track_changed(self):
        """ the moves (and track) for the view came: where the object was lost """
        c, spans = self.clip, []
        p = c.proxy
        if c.following and p and p.get('boxes'):
            fps, table = self._frame_times()
            first = frame_at(p['start'], fps, table)
            end = self._out()
            run = None
            boxes = p['boxes']
            for i, b in enumerate(boxes + [()]):  # (the end closes the last run)
                if b is None and run is None:
                    run = i
                elif b is not None and run is not None:
                    spans.append((frame_start(first + run, fps, table, end), frame_start(first + i, fps, table, end)))
                    run = None
        if spans != self.lost_spans:
            self.lost_spans = spans
            self._show_marks()
        self._update_track_marks()

    def _update_track_marks(self):
        """ the timeline shows the object's marks, and where it was lost, in the Stabilize tab """
        if self.tab == "split":
            return
        c = self.clip
        follow = self.tab == "stabilize" and c.stab['mode'] == 'follow' and not c.is_image
        self.timeline.update(marks=[(m[0], "track") for m in c.stab['track']] if follow else [],
                             lost=list(self.lost_spans) if follow else [])

    def _show_marks(self):
        """ the list of the object's marks, each with a button to go there and one to remove it; then where it
        was lost. It is made again only when one of those changes, and not at once: a button of the list
        removing a mark is still handling its click. """
        c = self.clip
        fps, table = self._frame_times()
        key = (tuple(sorted(c.stab['track'])), tuple(self.lost_spans), clip_range(c), table is not None)
        if key == self.marks_key:
            return
        self.marks_key = key
        if self.marks_idle is None:
            self.marks_idle = GLib.idle_add(self._fill_marks)

    def _fill_marks(self):
        self.marks_idle = None
        c = self.clip
        box = self.marks_list
        child = box.get_first_child()
        while child is not None:
            box.remove(child)
            child = box.get_first_child()
        fps, table = self._frame_times()
        start, length = clip_range(c)

        def row(text, t, remove=None, css=None):
            r = Gtk.Box(spacing=4)
            r.append(label(text, css=css, hexpand=True, ellipsize=Pango.EllipsizeMode.END))
            go = Gtk.Button(label="Show", tooltip_text="Go to this frame", css_classes=["flat"])
            go.connect("clicked", lambda *_: self.seek(t))
            r.append(go)
            if remove is not None:
                r.append(icon_button("edit-delete-symbolic", "Remove this mark", remove))
            box.append(r)
        for m in sorted(c.stab['track']):
            outside = m[0] < start - 1e-6 or (length is not None and m[0] >= start + length - 1e-6)  # (track_marks)
            row("Marked at {}{}".format(time_text(m[0], fps, Units.frames, table),
                                        " (trimmed off)" if outside else ""),
                m[0], remove=lambda t=m[0]: self._remove_mark(t), css="numeric")
        shown = self.lost_spans[:8]
        for t0, t1 in shown:
            row("Lost {} – {}".format(time_text(t0, fps, Units.frames, table), time_text(t1, fps, Units.frames, table)),
                t0, css="error-text")
        if len(self.lost_spans) > len(shown):
            box.append(label("… lost in {} more places".format(len(self.lost_spans) - len(shown)), css="hint"))
        return False

    def _track_box(self):
        """ for the view (FrameView.track_at): the box around the object on the frame shown, in the Stabilize
        tab: where it was marked on this frame, or where it was tracked to (or last seen, where it was lost) """
        c = self.clip
        if self.tab != "stabilize" or c.stab['mode'] != 'follow' or c.is_image or self.marking:
            return None
        at = self._shown_start()
        if at is None:
            return None
        geo = follow_geometry(c)
        for m in c.stab['track']:
            if abs(m[0] - at) < 1e-4:
                return box_to_shown(m[1:], geo) + ("mark",)
        p = c.proxy
        if not c.following or not p or not p.get('boxes'):
            return None
        boxes = p['boxes']
        k = self._shown_index(p['start'])
        if k is None or not 0 <= k < len(boxes):
            return None
        if boxes[k] is not None:
            return box_to_shown(boxes[k], geo) + ("tracked",)
        seen = next((boxes[i] for i in range(k - 1, -1, -1) if boxes[i] is not None), None)
        return box_to_shown(seen, geo) + ("lost",) if seen is not None else None

    def media_source(self):
        """ (path, clip time at its start) of what GStreamer plays: the clip, or its stabilized preview
        (None while that isn't ready) """
        if self.preview_video():
            if self.clip.proxy_state != 'ready':
                return None
            return self.clip.proxy['path'], self.clip.proxy['start']
        return self.clip.path, 0.0

    def player_moved(self, t):
        """ playing moved the playhead to t """
        self.position = t
        self.timeline.update(position=t)
        self._update_time()

    def player_state(self, playing):
        self.play_btn.set_icon_name("media-playback-pause-symbolic" if playing else "media-playback-start-symbolic")

    def show_problem(self, text):
        self.banner.set_text(text)
        self.banner.set_visible(True)

    def hide_problem(self, text):
        """ hide the banner if it still says text """
        if self.banner.get_text() == text:
            self.banner.set_visible(False)

    def _strip_times(self, t0, t1, exact):
        """ the filmstrip's frames over t0..t1: {key (the time in ms, exact): time}. The exact frames have
        keys of their own: a quick one at the same time doesn't stand in for one when zoomed in """
        times = (t0 + (i + 0.5) * (t1 - t0) / self.STRIP_COUNT for i in range(self.STRIP_COUNT))
        return {(int(round(t * 1000)), exact): t for t in times}

    def _request_strip(self, t0=0.0, t1=None):
        """ ask for STRIP_COUNT small frames spread over t0..t1: the whole clip, or the kept part the
        timeline zooms in on when the clip is trimmed. Frames already there or on their way aren't asked
        for again; the zoomed-in frames from an earlier trim that are outside this one are let go. """
        c = self.clip
        if c.is_image or not self.caps.ffmpeg:
            return
        whole = self._strip_times(0.0, c.duration, False)
        zoomed = t1 is not None
        wanted = self._strip_times(t0, t1, True) if zoomed else whole
        if zoomed:
            for key in [k for k in c.strip_requested if k not in whole and k not in wanted]:
                c.strip.pop(key, None)
                c.strip_requested.discard(key)
                job = c.strip_jobs.pop(key, None)
                if job is not None:
                    job.cancel()  # (not started yet: it never will be; under way: its ffmpeg is stopped)
        th = 96
        tw = max(2, int(th * c.vw * float(c.vsar) / c.vh))
        caps, snap = self.caps, c.snapshot()
        for key, t in wanted.items():
            if key in c.strip_requested:
                continue
            c.strip_requested.add(key)

            def work(job, key=key, t=t):
                try:
                    # over the whole clip, any frame near t will do (keyframes are quicker); zoomed in, the
                    # nearest keyframe may be outside the kept part, so take the frame itself
                    data = extract_rgb(caps, snap.path, snap.video_index, t, tw, th, job, accurate=zoomed,
                                       background=True, orient=snap.orient, color=snap.color)
                except UserError:
                    return
                idle(self._strip_ready, c, key, t, tw, th, data, zoomed, snap.orient)
            c.strip_jobs[key] = self.app.light.submit(work, priority=1 if not zoomed else 2, name="filmstrip")

    def _request_zoomed_strip(self):
        """ when trimmed, frames for the kept part too, which the timeline spreads over its width """
        self.zoom_timer = None
        c = self.clip
        if c.trim_in > 0 or c.trim_out is not None:
            self._request_strip(c.trim_in, self._out())
        return False

    @staticmethod
    def _strip_ready(c, key, t, tw, th, data, exact, orient):
        c.strip_jobs.pop(key, None)
        if key not in c.strip_requested or c.orient != orient:  # let go, or turned, while it was being made
            return
        c.strip[key] = (t, rgb_texture(tw, th, data), exact)
        c.emit(ClipEvent.STRIP)

    def toggle_play(self):
        if not self.clip.is_image:
            self.player.toggle()

    def update_mute(self):
        self.player.update_mute()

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
        elif keyval in (Gdk.KEY_s, Gdk.KEY_S):
            if not self.clip.is_image:  # a split point here, in the Split tab
                self.set_tab("split")
                self.split_tab.place_at_playhead()
        elif keyval in (Gdk.KEY_m, Gdk.KEY_M) and not self.clip.is_image and self.caps.can_follow:
            self.set_marking(not self.marking)  # (mark the object to follow, in the Stabilize tab)
        elif keyval == Gdk.KEY_Escape and self.marking:
            self.set_marking(False)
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
        self.player.pause()

    def picture(self):
        """ the still in the view, when it is the frame at the playhead: (texture, StillFrames.shown,
        its time), for a panel that replaces this one to show until it has its own; else None """
        v, st = self.view, self.stills
        if v.paintable is not None or v.texture is None or v.blank or st.shown is None or not st.is_current():
            return None
        return v.texture, st.shown, st.shown_pos

    def dispose(self):
        """ when another clip is shown instead: stop playback and background work for this panel """
        self.clip.edit_position = self.position
        # what is typed in a time box and not yet taken is dropped: the focus leaving it as the panel goes
        # would take it, and change the clip under the panel that comes instead
        for box in (getattr(self, name, None) for name in ("trim_in_spin", "trim_out_spin", "image_dur")):
            if box is not None:
                box.on_change = box.on_typing = None
        if self.split_tab is not None:
            self.split_tab.detach()  # (the clip's SplitState, and the work it does, carry on)
        self.stills.stop()
        self.middle_frames.stop()  # (pictures of the clip turned another way must not come after)
        self.side_frames.stop()
        self.player.release()
        for t in (self.stab_timer, self.zoom_timer, self.marks_idle):
            if t:
                GLib.source_remove(t)
        self.marks_idle = None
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
        self.subtitle = label("Reading…", css="subtitle", ellipsize=Pango.EllipsizeMode.END, wrap=True, lines=2)
        self.badges = label("", css="badges", ellipsize=Pango.EllipsizeMode.END, visible=False)
        self.render_label = label("", css="subtitle", ellipsize=Pango.EllipsizeMode.END, visible=False)
        self.render_status = ""
        for w in (self.title, self.subtitle, self.badges, self.render_label):
            texts.append(w)
        box.append(texts)
        # the thumbnail and the texts: everything about the clip, in full (the row cuts its texts short).
        # Made when the pointer rests there, so it is never stale and the file isn't looked at till then
        for w in (self.thumb_stack, texts):
            w.set_has_tooltip(True)
            w.connect("query-tooltip", lambda w, x, y, kb, tip: (tip.set_markup(self.tooltip_markup()), True)[1])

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
            self.clip.emit(ClipEvent.EDIT)

    def _on_clip_event(self, clip, what):
        if what is ClipEvent.EDIT:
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
        badges = self.badge_list()
        self.badges.set_text("\n".join(badges))  # one a line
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

    def badge_list(self):
        """ what was done to the clip, as the row lists it """
        c, badges = self.clip, []
        if c.effective_crop:
            badges.append("cropped to {}×{}".format(c.crop[2], c.crop[3]))
        if not c.is_image and (c.trim_in > 0 or c.trim_out is not None):
            badges.append("trimmed {}–{} ({})".format(fmt_time(c.trim_in), fmt_time(c.trim_out or c.duration),
                                                      fmt_time(c.effective_duration)))
        if c.following:
            state = {"analyzing": " (tracking {}%)".format(int(c.stab_progress * 100)),
                     "error": " (tracking failed)"}.get(c.stab_state, "")
            badges.append("following an object" + state)
        elif c.stab_on:
            state = {"analyzing": " (analyzing {}%)".format(int(c.stab_progress * 100)),
                     "error": " (analysis failed)"}.get(c.stab_state, "")
            badges.append("stabilized" + state)
        if c.muted and c.has_audio:
            badges.append("muted")
        if c.subtitles and not c.is_image:
            badges.append("subtitles: " + ", ".join(subtitle_names(c)))
        return badges

    def tooltip_markup(self):
        """ everything about the clip, in full: its name and folder, what the file is, what was done to it """
        c, esc = self.clip, GLib.markup_escape_text
        lines = ["<b>{}</b>".format(esc(c.name)), esc(os.path.dirname(c.path))]
        try:
            lines.append(fmt_bytes(os.path.getsize(c.path)))
        except OSError:
            lines.append("The file can't be found")
        if c.state == 'probing':
            return "\n".join(lines + ["", "Reading…"])
        if c.state == 'error':
            return "\n".join(lines + ["", esc(c.error or "Can't be used"), "This file will be skipped."])
        # the file's own picture, upright (as the clip is before it is cropped or turned: those are changes)
        size = "{}×{}".format(max(2, int(round(c.width * c.sar))), c.height)
        if c.sar != 1:
            size += " (from {}×{} pixels that aren't square)".format(c.width, c.height)
        if c.is_image:
            about = ["Still image, {}, shown for {:g} s".format(size, c.image_duration)]
        else:
            about = ["{}, {}".format(size, "{} fps".format(fps_label(c.fps)) if c.fps else "frame rate unknown"),
                     "{} long, {} video, {}".format(fmt_time(c.duration), (c.vcodec or "unknown").upper(),
                                                    "with sound" if c.has_audio else "no sound")]
        if c.rotation:
            about.append("Turned {:g}° to stand upright, as the file asks".format(c.rotation))
        if c.hdr:
            about.append("HDR ({})".format(c.hdr))
        done = []
        if c.rotate or c.hflip:
            done.append(" and ".join(filter(None, ["turned {:g}°".format(c.rotate) if c.rotate else "",
                                                   "mirrored" if c.hflip else ""])))
        done += self.badge_list()
        if c.stab_on and c.stab_state == 'error' and c.stab_error:
            done.append(c.stab_error)
        if self.render_status:
            done.append(self.render_status)
        lines += [""] + [esc(t) for t in about]
        if done:
            lines += ["", "<b>Changes</b>"] + [esc(t[:1].upper() + t[1:]) for t in done]
        return "\n".join(lines)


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
        self.editor_tab = "edit"  # the panel's tab: "edit", or "split" (kept from clip to clip)
        self.stab_preview = "stabilized"  # the Stabilize tab's Preview: "original", "stabilized" or "compare"
        self.split_states = {}  # clip id -> SplitState, once its Split tab has been shown
        self.pending_split = None  # a video being added, to show in the Split tab once it has been read
        self.force_close = False
        self.thumb_timers = {}
        self.reordering = False
        self.changed_timer = None
        self.sizes_shown = None  # the clips' sizes in the Auto menu, so it is rebuilt only when they change
        self.mute_all = False
        self.size_auto = self.fps_auto = self.name_auto = self.dir_auto = True
        self.out_dir = None
        self.updating = Quiet()
        self.render_job = None
        self.render_count = 0
        self.codec = DEFAULT_CODEC  # the codec chosen: a VIDEO_CODECS encoder or COPY_CODEC
        self.hw_job = None  # testing the hardware encoders (_test_hardware)
        self.hw_testing = set()  # the ones whose test hasn't finished
        self.partial_path = None
        self.result_path = None
        self.banner_keys = {}

        header = Gtk.HeaderBar()
        add = Gtk.Button(icon_name="list-add-symbolic", tooltip_text="Add clips (Ctrl+O)")
        add.connect("clicked", lambda *_: self.choose_files())
        header.pack_start(add)
        menu = Gio.Menu()
        menu.append("Split a video…", "win.split")
        menu.append("What can this ffmpeg do?", "win.caps")
        menu.append("About", "win.about")
        mb = Gtk.MenuButton(icon_name="open-menu-symbolic", menu_model=menu, tooltip_text="Menu")
        header.pack_end(mb)
        # how times are shown and typed: in seconds, or as frame numbers (either can be typed: 12.5s, 300f)
        units = Gtk.Box(css_classes=["linked", "mode-switch"])
        tip = ("Show times {}. Either can be typed in a time box: 12.5s, 1:05.5 or 300f; a plain whole number "
               "is {}.")
        self.units_time = Gtk.ToggleButton(label="Time", active=not Units.frames,
                                           tooltip_text=tip.format("in seconds", "seconds"))
        self.units_frames = Gtk.ToggleButton(label="Frames", group=self.units_time, active=Units.frames,
                                             tooltip_text=tip.format("as frame numbers", "a frame number"))
        for b, frames in ((self.units_time, False), (self.units_frames, True)):
            b.connect("toggled", lambda b, f=frames: b.get_active() and self.set_units(f))
            units.append(b)
        header.pack_end(units)
        self.set_titlebar(header)
        self.header_widgets = (add, mb)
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
        self.sizes_btn = Gtk.MenuButton(label="Auto", margin_end=4,
                                        tooltip_text="Use the size of one of the clips, or a common size")
        self.sizes_pop = Gtk.Popover()
        self.sizes_btn.set_popover(self.sizes_pop)
        size.append(self.sizes_btn)
        self.w_spin = spin(16, 16384, 2, cb=lambda: self._size_edit("w"), width=6)
        self.h_spin = spin(16, 16384, 2, cb=lambda: self._size_edit("h"), width=6)
        size.append(self.w_spin)
        size.append(label("×"))
        size.append(self.h_spin)
        self.aspect = 16 / 9  # width / height kept while the lock is on
        self.lock_check = Gtk.CheckButton(label="Lock aspect ratio", margin_start=4)
        self.lock_check.connect("toggled", lambda *_: self._remember_aspect())
        size.append(self.lock_check)
        self.auto_btn = icon_button("edit-undo-symbolic", "Back to the automatic size and frame rate",
                                    self._auto_settings)
        size.append(self.auto_btn)
        g.attach(size, 1, 1, 3, 1)

        g.attach(label("Frame rate", xalign=1.0), 4, 1, 1, 1)
        self.fps_entry = Gtk.Entry(width_chars=7, tooltip_text="Frames per second, e.g. 30, 29.97 or 30000/1001")
        self.fps_entry.connect("changed", lambda *_: self._user_edit("fps"))
        g.attach(self.fps_entry, 5, 1, 1, 1)

        g.attach(label("Codec"), 0, 2, 1, 1)
        codec = Gtk.Box(spacing=6)
        self.codec_btn = Gtk.MenuButton(label=VIDEO_CODECS[DEFAULT_CODEC][0],
                                        tooltip_text="How the video is compressed. Opening this menu tests which "
                                        "hardware encoders (graphics cards) work on this computer.")
        self.codec_pop = Gtk.Popover()
        self.codec_pop.connect("show", lambda *_: self._codec_menu_opened())
        self.codec_btn.set_popover(self.codec_pop)
        codec.append(self.codec_btn)
        self.crf_spin = spin(0, 51, 1, value=20, width=4)
        self.crf_spin.set_tooltip_text("Lower is better quality and bigger files (18–23 is typical). It is x264's "
                                       "CRF; the other codecs use their closest setting.")
        codec.append(label("Quality", margin_start=12))
        codec.append(self.crf_spin)
        codec.append(label("lower = better, bigger", css="hint"))
        g.attach(codec, 1, 2, 3, 1)
        g.attach(label("Mute output", xalign=1.0), 4, 2, 1, 1)
        self.mute_switch = Gtk.Switch(halign=Gtk.Align.START, valign=Gtk.Align.CENTER,
                                      tooltip_text="Make a video with no sound track")
        self.mute_switch.connect("notify::active", lambda *_: self._mute_all_changed())
        g.attach(self.mute_switch, 5, 2, 1, 1)
        # (what the codec chosen means here, when there is something to say: below them)
        self.codec_note = label("", css="hint", hexpand=True, ellipsize=Pango.EllipsizeMode.END, visible=False)
        g.attach(self.codec_note, 1, 3, 6, 1)

        # only shown when there are HDR clips
        self.hdr_label = label("HDR")
        g.attach(self.hdr_label, 0, 4, 1, 1)
        self.hdr_box = Gtk.Box(spacing=6)
        self.hdr_switch = Gtk.Switch(active=True, valign=Gtk.Align.CENTER,
                                     tooltip_text="On: when every clip is HDR of the same kind, the video is "
                                     "saved as HDR (10-bit). Otherwise HDR clips are converted to SDR, so "
                                     "all clips match.\nOff: always convert HDR to SDR.\n"
                                     "The preview and the pictures in this window are always SDR.")
        self.hdr_switch.connect("notify::active", lambda *_: (self._update_hdr_note(), self._update_codec_ui()))
        self.hdr_box.append(self.hdr_switch)
        self.hdr_box.append(label("Keep HDR when all clips are HDR"))
        self.hdr_note = label("", css="hint", hexpand=True, ellipsize=Pango.EllipsizeMode.END)
        self.hdr_box.append(self.hdr_note)
        g.attach(self.hdr_box, 1, 4, 6, 1)
        self.hdr_label.set_visible(False)
        self.hdr_box.set_visible(False)
        return g

    # ----- the codec

    def codec_label(self, key):
        """ what the Codec button says for this choice """
        if key == COPY_CODEC:
            return "Don't re-encode"
        if key == "libx264" and self.caps.checked and self.caps.h264_encoder not in (None, "libx264"):
            return "H.264 ({})".format(self.caps.h264_encoder)
        return VIDEO_CODECS[key][0]

    def codec_status(self, key):
        """ (whether it can be chosen now, why not in a few words or "", more for its tooltip) """
        caps = self.caps
        if key == COPY_CODEC:
            why = copy_problem(self.clips, self.hdr_switch.get_active())
            if why:
                return False, "not now", "Can't keep the video as it is: {}.".format(why)
            return True, "", ("The video is saved as it is, as quick as copying it, with no quality lost. It "
                              "keeps its own size and frame rate.")
        name, family, vendor = VIDEO_CODECS[key]
        if key == "libx264":
            return True, "", "The most widely played codec."
        if not caps.checked:
            return False, "", "Checking ffmpeg…"
        if key not in caps.encoders:
            return False, "not in this ffmpeg", "This ffmpeg wasn't built with {}.".format(key)
        if not vendor:
            return True, "", ("About half the size of H.264 at the same quality, but slower to encode, and some "
                              "older devices can't play it.")
        if key in self.hw_testing:
            return False, "testing…", "Trying a short test encode with it…"
        result = caps.hw.get(key)
        if result is True:
            return True, "", ("Encoded by the graphics card ({}): much quicker, but the files are bigger at the "
                              "same quality.".format(vendor))
        if result is None:
            return False, "not tested", "Open this menu to test it."
        return False, result.split(" (")[0], "Not available: {}.".format(result)

    def codec_problem(self, key):
        """ why the chosen codec can't make this video (None when it can). Not for COPY_CODEC: see copy_problem """
        if key == COPY_CODEC:
            return None
        ok, short, more = self.codec_status(key)
        return None if ok else "{} can't be used. {}".format(VIDEO_CODECS[key][0], more)

    def _codec_menu_opened(self):
        """ the first time the menu opens, the hardware encoders are tested (once a session) """
        if self.caps.checked and self.hw_job is None and any(e not in self.caps.hw for e in self.caps.hw_encoders()):
            self._test_hardware()
        self._fill_codec_menu()

    def _fill_codec_menu(self):
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=2, margin_top=4, margin_bottom=4)

        def heading(text):
            box.append(label(text, css="hint", margin_start=8, margin_top=6))

        def row(key):
            ok, short, more = self.codec_status(key)
            line = Gtk.Box(spacing=6, tooltip_text=more or None)
            b = Gtk.Button(sensitive=ok, hexpand=True)
            b.add_css_class("flat")
            inner = Gtk.Box(spacing=8)
            check = Gtk.Image.new_from_icon_name("object-select-symbolic")
            check.set_opacity(1.0 if key == self.codec else 0.0)
            inner.append(check)
            inner.append(label(self.codec_label(key) if key == COPY_CODEC else VIDEO_CODECS[key][0]))
            b.set_child(inner)
            b.connect("clicked", lambda *_: self._pick_codec(key))
            line.append(b)
            if key in self.hw_testing:
                line.append(Gtk.Spinner(spinning=True))
            if short:  # (only why it can't be chosen)
                line.append(label(short, css="hint", xalign=1.0, margin_end=8, max_width_chars=24,
                                  ellipsize=Pango.EllipsizeMode.END))
            box.append(line)

        heading("Software")
        for key in ("libx264", "libx265"):
            row(key)
        heading("Hardware (graphics card)")
        hw = self.caps.hw_encoders()
        for key in hw:
            row(key)
        if not self.caps.checked:
            box.append(label("Checking ffmpeg…", css="hint", margin_start=8))
        elif not hw:
            box.append(label("This ffmpeg has no hardware encoders.", css="hint", margin_start=8))
        box.append(Gtk.Separator(margin_top=4, margin_bottom=4))
        row(COPY_CODEC)
        self.codec_pop.set_child(box)

    def _pick_codec(self, key):
        self.codec = key
        self.codec_pop.popdown()
        self._update_codec_ui()

    def _test_hardware(self):
        """ try each hardware encoder this ffmpeg has (Caps.test_encoder), all at once; the menu shows each
        result as it comes """
        encs = self.caps.hw_encoders()
        if not encs or self.hw_job is not None:
            return
        self.hw_job = job = Job(name="hardware")
        self.hw_testing = set(encs)

        def test(enc):
            try:
                why = self.caps.test_encoder(enc, job)
            except Cancelled:
                why = "the test was stopped"
            except Exception as e:
                report_exception(*sys.exc_info(), context="hardware test")
                why = str(e) or "the test failed"
            idle(self._hw_result, job, enc, why)
        for enc in encs:
            threading.Thread(target=test, args=(enc,), daemon=True, name="hw-test").start()
        self._update_codec_ui()

    def _hw_result(self, job, enc, why):
        if job is not self.hw_job:
            return
        self.caps.hw[enc] = why or True
        log("hardware encoder", enc, "works" if not why else "is not available: " + why)
        self.hw_testing.discard(enc)
        if not self.hw_testing:
            self.hw_job = None
        self._update_codec_ui()

    def _update_codec_ui(self):
        """ the Codec button and its note, for the clips and the choice as they are now """
        key = self.codec
        self.codec_btn.set_label(self.codec_label(key))
        ok, short, more = self.codec_status(key)
        if key == COPY_CODEC or (not ok and self.caps.checked):
            note = more
        else:
            note = more if key != "libx264" else ""
            plan = self._hdr_plan()[0] if self.caps.checked else None
            if plan and plan['encoder'] != key:
                note = "HDR is kept, so the video is encoded with {} ({}).".format(ENCODER_NAMES[plan['encoder']],
                                                                                 plan['encoder'])
        self.codec_note.set_text(note)
        self.codec_note.set_visible(bool(note))
        self.codec_note.set_tooltip_text(note or None)
        if self.render_job is None:
            self.crf_spin.set_sensitive(not (key == COPY_CODEC and ok))
        if self.codec_pop.get_visible():
            self._fill_codec_menu()

    def ask_reencode(self, why, go):
        """ Don't re-encode was chosen, but can't be done (why): offer to encode with H.264 instead, then go() """
        message_dialog(self, "Can't save without re-encoding", "The video can't be kept as it is: {}.".format(why),
                       kind="question", buttons=[("Cancel", None, None), ("Encode with H.264", "go", "suggested")],
                       on_response=lambda r: r == "go" and (self._pick_codec(DEFAULT_CODEC), go()))

    def _hdr_plan(self):
        """ hdr_plan for the clips as they are now """
        colors = [c.color for c in self.clips if c.state == 'ok']
        return hdr_plan(self.caps, colors, self.hdr_switch.get_active())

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
        self.combine_btn = Gtk.Button(label="Export Video", css_classes=["suggested-action"])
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

    def tracker_ready(self):
        """ whether an object can be followed is known (Caps.check_tracker, after caps_ready) """
        for c in self.clips:
            if c.following:
                self.app.request_stab(c, priority=1)  # (it failed meanwhile: not known yet)
        if self.panel is not None:
            self.show_panel(self.panel.clip)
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
            self.app.light.submit(lambda job, snap=c.snapshot(): self._thumbnail(job, c, snap), priority=2,
                                  name="thumbnail")
        c.emit(ClipEvent.PROBE)
        if self.pending_split is not None and c.path == self.pending_split:
            self.pending_split = None
            self._show_split(c)

    @staticmethod
    def _thumb_time(c):
        """ a frame a little way into the kept part of the clip """
        return None if c.is_image else c.trim_in + min(c.effective_duration * 0.1, 5.0)

    @staticmethod
    def _thumb_kept(c):
        """ the part of the clip its thumbnail's frame must come from (extract_rgb's kept) """
        return None if c.is_image else (c.trim_in, c.trim_out)

    def _thumbnail(self, job, c, snap):
        """ in a worker: the thumbnail of clip c, as it was when asked for (snap) """
        if c.removed or not self.caps.ffmpeg:
            return
        th = 126
        tw = max(2, min(400, int(th * snap.vw * float(snap.vsar) / snap.vh)))
        orient = snap.orient
        try:
            data = extract_rgb(self.caps, snap.path, snap.video_index, self._thumb_time(snap), tw, th, job,
                               accurate=False, background=True, orient=orient, color=snap.color,
                               kept=self._thumb_kept(snap))
        except UserError as e:
            log("no thumbnail for", c.path, "|", e)
            idle(self._thumb_failed, c)
            return
        idle(self._thumb_done, c, tw, th, data, orient, self._thumb_kept(snap))

    def _list_thumb_wanted(self, c):
        """ (crop, time) the list thumbnail should show, or None when the plain thumbnail will do """
        t = self._thumb_time(c)
        if c.effective_crop is None and (c.is_image or (c.trim_in <= 0 and c.trim_out is None)):
            return None  # (an end trimmed off can leave the plain one's frame out, though its time is kept)
        return (c.effective_crop, t, c.orient, self._thumb_kept(c))

    def _refresh_list_thumb(self, c):
        """ after an edit: remake the list thumbnail if the crop or trim changed (once the edits settle) """
        want = self._list_thumb_wanted(c)
        if want == c.list_thumb_for:
            return
        if want is None:
            c.list_thumb = c.list_thumb_for = None
            c.emit(ClipEvent.THUMB)
            return
        timer = self.thumb_timers.pop(c.id, None)
        if timer:
            GLib.source_remove(timer)

        def make():
            self.thumb_timers.pop(c.id, None)
            if c.removed or self._list_thumb_wanted(c) != want:
                return False
            if c.thumb is not None and not c.thumb_fits():  # the editor's too: of the kept part
                self.app.light.submit(lambda job, snap=c.snapshot(): self._thumbnail(job, c, snap), priority=1,
                                      name="thumbnail")
            crop, t, orient, kept = want
            w, h = (crop[2], crop[3]) if crop else (c.vw, c.vh)
            th = 126
            tw = max(2, min(400, int(th * w * float(c.vsar) / h)))

            def work(job):
                try:
                    data = extract_rgb(self.caps, c.path, c.video_index, t, tw, th, job, accurate=False,
                                       background=True, crop=crop, orient=orient, color=c.color, kept=kept)
                except UserError as e:
                    log("no thumbnail for", c.path, "|", e)
                    return
                idle(done, data)

            def done(data):
                if self._list_thumb_wanted(c) == want:  # still what the clip looks like
                    c.list_thumb, c.list_thumb_for = rgb_texture(tw, th, data), want
                    c.emit(ClipEvent.THUMB)
            self.app.light.submit(work, priority=1, name="list thumbnail")
            return False
        self.thumb_timers[c.id] = GLib.timeout_add(400, make)

    @staticmethod
    def _thumb_failed(c):
        c.thumb_failed = True
        c.emit(ClipEvent.THUMB)

    @staticmethod
    def _thumb_done(c, tw, th, data, orient=(0, False), span=None):
        if c.orient != orient:
            return  # turned or mirrored again meanwhile; a newer one is on its way
        c.thumb, c.thumb_orient, c.thumb_span = rgb_texture(tw, th, data), orient, span
        c.emit(ClipEvent.THUMB)

    def _on_clip_event(self, clip, what):
        if what is ClipEvent.PROBE and self._selected_clip() is clip:
            self.show_panel(clip)  # it was showing "Reading…"
        if what is ClipEvent.EDIT:
            if clip.thumb_orient != clip.orient and clip.state == 'ok':
                self.app.light.submit(lambda job, snap=clip.snapshot(): self._thumbnail(job, clip, snap),
                                      priority=1, name="thumbnail")
            self._refresh_list_thumb(clip)
        if what in (ClipEvent.PROBE, ClipEvent.EDIT, ClipEvent.STAB):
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
        c.drop_strip()
        st = self.split_states.pop(c.id, None)
        self.app.cancel_stab(c)
        self.app.cancel_speech(c)
        self.app.drop_proxy(c)
        if self.panel is not None and self.panel.clip is c:
            self.show_panel(None)
        idx = self.clips.index(c)
        self.clips.remove(c)
        row = self.rows.pop(c.id)
        c.unlisten(row._on_clip_event)
        self.listbox.remove(row)
        if st is not None:
            st.dispose()  # its search (unless the pieces made from it use it too), and saving pieces, stop
        if self.clips:
            self.listbox.select_row(self.rows[self.clips[min(idx, len(self.clips) - 1)].id])
        self.on_clips_changed()

    def split_state(self, clip):
        """ the clip's split points and what is made of its pieces (its Split tab shows them) """
        st = self.split_states.get(clip.id)
        if st is None:
            st = self.split_states[clip.id] = SplitState(self, clip)
        return st

    def break_clip(self, c, pieces):
        """ split clip c into `pieces` [(start, end)] of its kept part, in order: c becomes the first, and a
        copy of it each of the others, right after it, each with the same crop and settings. The first is
        then shown, in the Edit tab. """
        if self.render_job or c not in self.clips or not pieces:
            return
        end = c.trim_out  # None: to the video's real end
        full = end if end is not None else c.duration
        st = self.split_states.get(c.id)
        tracked = self._tracked_box_at(c)  # (before c is trimmed to its first piece)
        news = []
        for a, b in pieces[1:]:
            n = c.duplicate()
            n.trim_in, n.trim_out, n.edit_position = a, end if b >= full - 1e-6 else b, a
            news.append(n)
        a, b = pieces[0]
        c.trim_in, c.trim_out, c.edit_position = a, end if b >= full - 1e-6 else b, a
        if self.panel is not None and self.panel.clip is c:
            self.panel.position = a  # (the panel keeps this for c when it goes)
        idx = self.clips.index(c) + 1
        for i, n in enumerate(news):
            self.clips.insert(idx + i, n)
            row = ClipRow(self, n)
            self.rows[n.id] = row
            self.listbox.insert(row, idx + i)
            n.listen(self._on_clip_event)
            if st is not None:  # the search is of the same file: the pieces can use it too
                ns = self.split_states[n.id] = SplitState(self, n, st.analysis)
                ns.threshold, ns.min_len = st.threshold, st.min_len
        for clip in [c] + news:
            # following an object: a piece with no mark of it of its own is marked where it starts, where the
            # whole clip's track has it
            if tracked is not None and clip.stab['mode'] == 'follow' and not track_marks(clip):
                got = tracked(clip.trim_in)
                if got is not None:
                    clip.stab['track'] = tuple(sorted(clip.stab['track'] + (got,)))
            clip.emit(ClipEvent.EDIT)
            self.app.request_stab(clip, priority=1)  # each piece is analysed for itself
        if st is not None:
            st.reset_points()  # they are the ends of the pieces now
        self.editor_tab = "edit"
        row = self.rows[c.id]
        if self.listbox.get_selected_row() is not row:
            self.listbox.select_row(row)
        self.show_panel(c)
        self.on_clips_changed()

    def _tracked_box_at(self, c):
        """ for a clip that follows an object, once it has been tracked: t -> a mark of the object on the frame
        shown at t ((time, x, y, w, h), see DEFAULT_STAB), from its track (where it was lost, from the nearest
        frame it wasn't); None otherwise """
        p = c.proxy
        if not c.following or not p or not p.get('boxes') or not any(p['boxes']):
            return None
        boxes = p['boxes']
        fps = float(c.fps or 30)
        table = frame_table(self.caps, c.path, c.video_index)
        first = frame_at(p['start'], fps, table)

        def at(t):
            k = frame_at(t, fps, table)
            i = min(max(k - first, 0), len(boxes) - 1)
            near = min((j for j, b in enumerate(boxes) if b is not None), key=lambda j: abs(j - i))
            return (round(frame_start(k, fps, table), 6),) + tuple(boxes[near])
        return at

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

    def choose_split(self):
        """ ask which video to split, and show it in the Split tab """
        clip = self._selected_clip()
        start = os.path.dirname(clip.path) if clip else None
        pick_video(self, "Split which video?", lambda p: p and self.open_split(p), start)

    def open_split(self, path):
        """ show a video in the Split tab: its clip in the list (the selected one, if that is of it), or
        it is added first """
        path = os.path.abspath(path)
        sel = self._selected_clip()
        clip = sel if sel is not None and sel.path == path else next((c for c in self.clips if c.path == path), None)
        if clip is None or clip.state == 'probing':
            self.pending_split = path
            if clip is None:
                self.add_paths([path])
            return
        self._show_split(clip)

    def _show_split(self, clip):
        if clip.state != 'ok' or clip.is_image:
            return
        self.editor_tab = "split"
        row = self.rows[clip.id]
        if self.listbox.get_selected_row() is not row:
            self.listbox.select_row(row)  # (its panel opens in the Split tab)
        elif self.panel is not None and self.panel.clip is clip:
            self.panel.set_tab("split")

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
        carry = None
        if self.panel is not None:
            if self.panel.clip is clip:  # (built again: what ffmpeg can do is known now, say)
                carry = self.panel.picture()
            self.panel.dispose()
            self.panel_box.remove(self.panel)
            self.panel = None
        if clip is not None and clip.state == 'ok':
            self.panel = ClipEditor(self, clip, carry)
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
            with self.updating:
                if which == "w":
                    self.h_spin.set_value(round_up_even(int(round(w / self.aspect))))
                else:
                    self.w_spin.set_value(round_up_even(int(round(h * self.aspect))))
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

    def output_fps(self):
        return float(parse_fps(self.fps_entry.get_text()) or 30)

    def set_units(self, frames):
        """ show times in seconds, or (frames) as frame numbers: see Units """
        if Units.frames != frames:
            Units.frames = frames
            if self.panel is not None:
                self.panel.units_changed()

    def on_clips_changed(self):
        ok = [c for c in self.clips if c.state == 'ok']
        with self.updating:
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
        dirs = {os.path.dirname(os.path.abspath(c.path)) for c in self.clips}
        show_folder(self.dir_btn, self.out_dir, dirs.pop() if len(dirs) == 1 else None)
        self._fill_sizes(ok)
        self._update_hdr_note()
        self._update_codec_ui()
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
        exporting = any(st.save_job is not None for st in self.split_states.values())
        can = bool(ok) and not waiting and self.caps.checked and self.caps.ok and self.render_job is None \
            and not exporting and (self.caps.tracker_checked or not any(c.following for c in ok))
        self.combine_btn.set_sensitive(can)
        self.combine_btn.set_tooltip_text("Not while pieces of a clip are being exported" if exporting else None)

    def _fill_sizes(self, ok):
        counts = {}
        for c in ok:
            size = c.display_size
            counts[size] = counts.get(size, 0) + 1
        if counts == self.sizes_shown:
            return
        self.sizes_shown = counts
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=2)

        def item(w, h, note):
            b = Gtk.Button(label="{} × {}   ({})".format(w, h, note))
            b.add_css_class("flat")
            b.get_child().set_xalign(0.0)
            b.connect("clicked", lambda _b: self._pick_size(w, h))
            box.append(b)
        # the clips' sizes, most used first; then the common ones that aren't among them
        for (w, h), n in sorted(counts.items(), key=lambda kv: -kv[1]):
            item(w, h, "{} clip{}".format(n, "" if n == 1 else "s"))
        if not counts:
            box.append(label("No clips yet", css="hint", margin_start=12, margin_top=4, margin_bottom=4))
        box.append(Gtk.Separator(margin_top=4, margin_bottom=4))
        for w, h, note in COMMON_SIZES:
            if (w, h) not in counts:
                item(w, h, note)
        self.sizes_pop.set_child(box)

    def _pick_size(self, w, h):
        self.sizes_pop.popdown()
        self.size_auto = False
        with self.updating:
            self.w_spin.set_value(round_up_even(w))
            self.h_spin.set_value(round_up_even(h))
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
            return RenderSettings(round_up_even(w), round_up_even(h), fps, self.mute_all), None
        name = self.name_entry.get_text().strip() or "combined.mkv"
        if "/" in name:
            message_dialog(self, "Invalid file name", "The file name can't contain “/”. Choose the folder with "
                           "the button next to it.")
            return None
        name = mkv_name(name)
        if not self.out_dir or not os.path.isdir(self.out_dir) or not os.access(self.out_dir, os.W_OK):
            message_dialog(self, "Can't save there", "The folder {} doesn't exist or isn't writable. "
                           "Choose another folder.".format(self.out_dir))
            return None
        s = RenderSettings(round_up_even(w), round_up_even(h), fps, self.mute_all, int(self.crf_spin.get_value()),
                           codec=self.codec)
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
        copying = not preview and s.codec == COPY_CODEC  # (the one video saved as it is: copy_command)
        if copying:
            why = copy_problem(clips, self.hdr_switch.get_active())
            if why:
                self.ask_reencode(why, lambda: self.start_render(False))
                return
        elif not preview:
            why = self.codec_problem(s.codec)
            if why:
                message_dialog(self, "Can't use this codec", why + " Choose another codec.")
                return
            s.hdr, note = self._hdr_plan()
            if note:
                log(note)
        try:
            parts_dir = session_dir("parts")
            parts = [] if copying else [part_spec(self.caps, c, s, parts_dir, preview) for c in clips]
            tracks = [] if preview else subtitle_tracks(clips)
            if tracks:
                subtitle_codec(self.caps)  # (can it write them? Before the clips are encoded)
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
        # each subtitle track's file, written once the parts are made (where each starts is known then)
        subs = [(os.path.join(session_dir(), "subtitles-{}-{}.srt".format(self.render_count, k)), t)
                for k, t in enumerate(tracks)]
        sub_files = [(path, t['lang'], t['title'], t['default']) for path, t in subs]
        join_cmd = copy_command(self.caps, s, clips[0], partial, sub_files) if copying else \
            join_command(self.caps, s, list_file, partial, preview, sub_files)
        keep, keep_dirs = self._ram_keep(parts)
        if copying:  # (it needs no temporary files: the clips' parts are left for the next export to reuse)
            keep_dirs = []
        for c in self.clips:
            self.rows[c.id].set_render_status("waiting…" if c.state == 'ok' else "")
        self.partial_path = partial
        self.render_job = Job(name="render")
        self._set_busy(True, "Making a preview…" if preview else "Starting…")
        if not preview:
            self._set_compact(True, os.path.basename(target))
        threading.Thread(target=self._render_thread, daemon=True, name="render",
                         args=(self.render_job, parts, list_file, join_cmd, partial, target, preview, keep,
                               keep_dirs, subs, (clips[0].id, clips[0].duration) if copying else None)).start()

    def _ram_keep(self, parts):
        """ the temporary files still needed: this run's parts and motion data, and each clip's
        current motion data and stabilized preview (which the editor may be using) """
        keep = ({p['out'] for p in parts} | {p['analysis']['trf'] for p in parts if p['analysis']}
                | {p['moves']['file'] for p in parts if p['moves']})
        for c in self.clips:
            if c.proxy and c.proxy.get('path'):
                keep.add(c.proxy['path'])
            if c.state == 'ok' and c.stab_on and self.caps.stab_method == "vidstab":
                try:
                    keep.add(analysis_spec(self.caps, c)['trf'])
                except (UserError, Cancelled):
                    pass
        return keep, [session_dir(d) for d in ("parts", "stab", "proxy")]

    def _ram_warning(self, clips, parts, s, preview, parts_dir):
        """ estimate the RAM the temporary files need; a warning text if it may not fit """
        need = sum(estimate_part_bytes(self.caps, c, s, preview)
                   for c, p in zip(clips, parts) if not os.path.exists(p['out']))
        # vid.stab's motion data: about 2-3 KB per frame
        need += sum(3000 * float(c.fps or 30) * c.effective_duration
                    for c, p in zip(clips, parts) if p['analysis'] and p['analysis']['kind'] == 'motion'
                    and not os.path.exists(p['analysis']['trf']))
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

    def _render_thread(self, job, parts, list_file, join_cmd, partial, target, preview, keep, keep_dirs, subs=(),
                       copying=None):
        """ encode each clip that changed into its part, then join the parts (with the subtitle tracks: subs,
        [(the file to write, the track: subtitle_tracks)]). copying: (clip id, its length) when there are no
        parts: join_cmd copies that clip's video as it is (copy_command). """
        ok = False
        failed_clip = None  # the id of the clip whose part is being made: the one to blame if it fails
        total = copying[1] if copying else sum(p['duration'] for p in parts) or 1.0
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
                failed_clip = cid
                spec = p['analysis']
                if spec and not os.path.exists(spec['trf']):
                    what = "tracking the object" if spec['kind'] == 'track' else "analyzing camera motion"
                    idle(self._render_status, "{} in {}…".format(what.capitalize(), which))
                    run_analysis(self.caps, spec, job,
                                 lambda f, cid=cid, what=what: idle(self._row_status, cid,
                                                                    "{} {}%".format(what, int(f * 100))))
                if p['moves']:
                    write_stab_moves(self.caps, p['moves'], job)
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
            failed_clip = None
            if copying:
                failed_clip = cid = copying[0]
                idle(self._render_status, "Copying the video…")
                offsets = [0.0]
            else:
                idle(self._render_status, "Joining the clips…")
                idle(self._render_progress, 1.0, None)
                write_concat_list(list_file, [p['out'] for p in parts])
                offsets = part_offsets(self.caps, parts, job) if subs else []
            for path, track in subs:
                write_subtitle_track(path, track, offsets)
            job.run_progress(join_cmd, total, (lambda f: idle(self._copy_progress, cid, f)) if copying else
                             (lambda f: None), background=True)
            if copying:
                idle(self._row_status, cid, "✓ copied as it is")
                failed_clip = None
            if not preview:
                os.replace(partial, target)
            ok = True
            idle(self._render_done, target, preview, None, None)
        except Cancelled:
            idle(self._render_done, target, preview, "cancelled", None)
        except UserError as e:
            if "No space left on device" in (e.details or "") and failed_clip is not None:
                e = UserError(ram_full_message(), e.details)  # the RAM folder filled up, not the disk
            idle(self._render_done, target, preview, e, failed_clip)
        except Exception as e:
            report_exception(*sys.exc_info(), context="render")
            idle(self._render_done, target, preview, UserError(str(e)), failed_clip)
        finally:
            for f in ([] if ok else [partial]) + [list_file] + [path for path, _ in subs]:
                try:
                    os.remove(f)
                except OSError:
                    pass

    def _copy_progress(self, cid, f):
        self._row_status(cid, "copying {}%".format(int(f * 100)))
        self._render_progress(f, None)

    def _row_status(self, cid, text):
        row = self.rows.get(cid)
        if row is not None:
            row.set_render_status(text)

    def _set_busy(self, busy, text=""):
        for w in (self.listbox, self.drop_add, self.name_entry, self.dir_btn, self.w_spin, self.h_spin,
                  self.lock_check, self.sizes_btn, self.auto_btn, self.fps_entry, self.crf_spin, self.mute_switch,
                  self.codec_btn):
            w.set_sensitive(not busy)
        self.progress.set_visible(busy)
        self.progress.set_fraction(0)
        self.cancel_btn.set_visible(busy)
        self.combine_btn.set_visible(not busy)
        self.folder_btn.set_visible(False)
        self.play_btn.set_visible(False)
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

    def _render_done(self, target, preview, err, failed_clip):
        """ the render thread finished: err is None, "cancelled" or the error; failed_clip the id of the clip
        whose part it was making when it failed (None: while joining, or not that kind of failure) """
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
            failed = cid == failed_clip and err not in (None, "cancelled")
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
        saving = [st for st in self.split_states.values() if st.save_job is not None]
        if (self.render_job is None and not saving) or self.force_close:
            self.show_panel(None)  # stops its playback and background work
            for st in list(self.split_states.values()):
                st.dispose()  # searches and saving pieces stop (an unfinished piece is removed)
            if self.changed_timer:
                GLib.source_remove(self.changed_timer)
                self.changed_timer = None
            return False
        if self.render_job is None:
            message_dialog(self, "Stop saving the pieces?", "The pieces already saved are kept; the ones still "
                           "being made are removed.", kind="question",
                           buttons=[("Keep going", None, None), ("Stop and close", "stop", "destructive")],
                           on_response=lambda r: r == "stop" and (setattr(self, "force_close", True), self.close()))
            return True
        message_dialog(self, "Stop making the video?", "The video isn't finished. Closing now throws away "
                       "what has been done so far.", kind="question",
                       buttons=[("Keep going", None, None), ("Stop and close", "stop", "destructive")],
                       on_response=self._really_close)
        return True

    def _really_close(self, r):
        if r == "stop" and self.render_job:
            self.render_job.cancel()
            self.render_job = None
            self.force_close = True  # (pieces being saved stop too)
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


def scene_scores(caps, src, job, on_batch, fps_mode=True, span=None):
    """ one pass through the video, decoding every frame once (and never seeking, so even a huge file is
    just read from start to end; with span = (start, end) only that part, after one indexed seek; an end
    of None is the video's end).
    Times are the video's own (from its start), also within a span. Passed on in batches while ffmpeg works:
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
    cmd = [caps.ffmpeg, "-nostdin", "-hide_banner", "-nostats", "-loglevel", "info"]
    offset = 0.0
    if span:
        offset = span[0]
        if offset > 0:
            cmd += ["-ss", secs(offset)]  # frame t of the video comes out at t - offset
        if span[1] is not None:
            cmd += ["-t", secs(span[1] - span[0])]
    cmd += ["-i", src['path'], "-filter_complex", graph, "-map", "[t]"]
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
                printed[who] = round(float(t.group(1)) + offset, 6) if t else None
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
            return scene_scores(caps, src, job, on_batch, fps_mode=False, span=span)
        raise UserError(ffmpeg_summary(err) or "ffmpeg couldn't read the whole video.",
                        err + "\n\n$ " + shlex.join(cmd))


def propose_cuts(times, scores, threshold, min_len, duration, fixed=(), start=0.0):
    """ where to cut: frames whose scene score reaches the threshold, the strongest first, skipping any
    closer than min_len to a cut already chosen (or to the start or end: `start` and `duration`, the
    times the part being split starts and ends). [(time, score)] """
    chosen = sorted(fixed)
    found = []
    for i in sorted((i for i, s in enumerate(scores) if s >= threshold), key=lambda i: -scores[i]):
        t = times[i]
        if t - start < min_len or duration - t < min_len:
            continue
        k = bisect.bisect_left(chosen, t)
        if (k > 0 and t - chosen[k - 1] < min_len) or (k < len(chosen) and chosen[k] - t < min_len):
            continue
        chosen.insert(k, t)
        found.append((t, scores[i]))
    return sorted(found)


class SplitData:
    """ what the analysis has found. Its thread adds to it; the window and the cut-finding worker read
    copies. One lock, held only briefly, so the window never waits on the analysis. """

    def __init__(self, bins):
        self.lock = threading.Lock()
        self.times, self.scores, self.keyframes = [], [], []
        self.pics = {}       # time (to the ms) -> rgb bytes of the analysis picture
        self.pic_heap = []   # (score, time to the ms): the weakest picture is dropped first
        self.bins = [0.0] * bins  # the highest score in each slice of the video, for the graph
        self.origin = 0.0    # the graph's time scale: from origin (where the part split starts) to duration
        self.duration = 0.0
        self.reached = 0.0

    def set_duration(self, duration, origin=None):
        with self.lock:
            self.duration = duration
            if origin is not None:
                self.origin = self.reached = origin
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
                    self.duration = self.origin + (self.reached - self.origin) * 1.1 + 1
                    self._rebin()
                else:
                    self._bin(scores)
        return new

    def _bin(self, scores):
        n, o, bins = len(self.bins), self.origin, self.bins
        d = self.duration - o
        if d <= 0:
            return
        for t, s in scores:
            i = min(n - 1, max(0, int((t - o) / d * n)))
            if s > bins[i]:
                bins[i] = s

    def _rebin(self):
        self.bins = [0.0] * len(self.bins)
        self._bin(zip(self.times, self.scores))

    def graph_state(self):
        with self.lock:
            return list(self.bins), self.duration, self.reached, self.origin

    def snapshot(self):
        with self.lock:
            return list(self.times), list(self.scores), list(self.keyframes)

    def pic(self, k):
        with self.lock:
            return self.pics.get(k)


def clip_source(clip):
    """ a clip's file facts as the split functions take them: the probe's dict, with 'path' """
    return dict(dataclasses.asdict(clip.info), path=clip.path)


class CutGraph(Gtk.Widget):
    """ in the Split tab, just above the timeline and on its scale (they line up, also while it zooms): how
    much the picture changes at each moment, the threshold line, and the split points. Yellow: a cut found
    in the video; blue: one placed by hand; dashed: left out. A click on one selects it; drag it, or press the arrow keys (a frame; Shift: 10), to move
    it; a double click or Delete leaves a found one out (or uses it again) or removes one placed by hand.
    A click anywhere else places one there. It only draws and tells the tab (SplitTab): the numbers are
    worked out elsewhere. """
    SLOP = 4   # px a press on a split point must move before it drags
    REACH = 6  # px: how close to a split point a press must be to take it

    def __init__(self, timeline, tab):
        super().__init__()
        self.timeline, self.tab = timeline, tab
        self.set_hexpand(True)
        self.set_size_request(200, 84)
        self.set_focusable(True)
        self.bins, self.origin, self.end, self.reached = [], 0.0, 0.0, 0.0
        self.threshold = 0.3
        self.cuts = []         # [(time, kind)] as shown: "auto", "off", "manual"
        self.selected = None   # the index in cuts of the selected one
        self.piece = None      # (start, end) of the piece picked in the list
        self.hover_x = None
        self.drag = None       # while pressed: {"index" (None: not on a split point), "x0", "moving", "t"}
        self.first_hit = None  # the split point the first click of a double click was on
        click = Gtk.GestureClick()  # (before the drag, so a double click is told before the press moves anything)
        click.connect("pressed", self._pressed)
        self.add_controller(click)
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
        self.set_cursor_from_name("pointer")
        timeline.followers.append(self)  # redrawn with it, so they stay in line while it zooms

    def set_state(self, bins, end, reached, origin):
        self.bins, self.end, self.reached, self.origin = bins, end, reached, origin
        self.queue_draw()

    def _shown_t(self, i):
        """ where split point i is drawn: under the pointer while it is dragged """
        d = self.drag
        if d is not None and d["index"] == i and d["moving"] and d["t"] is not None:
            return d["t"]
        return self.cuts[i][0]

    def cut_near(self, x):
        best = None
        for i in range(len(self.cuts)):
            d = abs(self.timeline._x(self._shown_t(i)) - x)
            if d <= self.REACH and (best is None or d < best[0]):
                best = (d, i)
        return None if best is None else best[1]

    def _pressed(self, g, n, x, y):
        if n == 1:
            self.first_hit = self.cut_near(x)
        elif n == 2 and self.first_hit is not None and self.cut_near(x) == self.first_hit:
            self.tab.on_toggle(self.first_hit)

    def _drag_begin(self, g, x, y):
        if self.timeline.duration <= 0 or not self.is_sensitive():
            g.set_state(Gtk.EventSequenceState.DENIED)
            return
        self.grab_focus()
        i = self.cut_near(x)
        self.drag = {"index": i, "x0": x, "moving": False, "t": None}
        if i is not None:
            self.tab.on_select(i)
            self.set_cursor_from_name("ew-resize")

    def _drag_update(self, g, dx, dy):
        d = self.drag
        if d is None or (not d["moving"] and abs(dx) < self.SLOP):
            return
        d["moving"] = True
        if d["index"] is None:
            return
        d["t"] = self.tab.on_drag(d["index"], self.timeline._t(d["x0"] + dx), False)
        self.queue_draw()

    def _drag_end(self, g, dx, dy):
        d, self.drag = self.drag, None
        self.set_cursor_from_name("pointer")
        if d is None:
            return
        if d["index"] is not None:
            if d["moving"] and d["t"] is not None:
                self.tab.on_drag(d["index"], d["t"], True)
        elif not d["moving"]:
            self.tab.on_add(self.timeline._t(d["x0"]))
        self.queue_draw()

    def _key(self, ctrl, keyval, keycode, state):
        if self.selected is None:
            return False
        if keyval in (Gdk.KEY_Left, Gdk.KEY_Right):
            n = (10 if state & Gdk.ModifierType.SHIFT_MASK else 1) * (-1 if keyval == Gdk.KEY_Left else 1)
            self.tab.on_nudge(n)
        elif keyval in (Gdk.KEY_Delete, Gdk.KEY_KP_Delete, Gdk.KEY_BackSpace):
            self.tab.on_toggle(self.selected)
        elif keyval == Gdk.KEY_Escape:
            self.tab.on_select(None)
        else:
            return False
        return True

    def _motion(self, ctrl, x, y):
        self.hover_x = x
        if self.drag is None:
            self.set_cursor_from_name("ew-resize" if self.cut_near(x) is not None else "pointer")
            self.tab.on_hover(self.cut_near(x))
        self.queue_draw()

    def _leave(self, ctrl):
        self.hover_x = None
        self.tab.on_hover(None)
        self.queue_draw()

    def do_snapshot(self, snap):
        W, H = self.get_width(), self.get_height()
        snap.append_color(C("#1b1b1b"), R(0, 0, W, H))
        tl = self.timeline
        if tl.duration <= 0:
            return
        L = tl._layout()

        def x(t):
            return tl._x_in(L, t)
        a, b = L[0], L[1]
        top = 14  # room for the split points' heads
        gh = H - top
        if self.end > self.origin:  # what has been searched
            x0, x1 = x(self.origin), x(min(self.reached, self.end))
            snap.append_color(C("#262626"), R(x0, top, x1 - x0, gh))
        # the pieces, in alternating shades, and the one picked in the list
        bounds = [a] + sorted(t for t, k in self.cuts if k in ("auto", "manual") and a < t < b) + [b]
        for i in range(1, len(bounds) - 1, 2):
            x0, x1 = x(bounds[i]), x(bounds[i + 1])
            snap.append_color(C("rgba(255,255,255,0.05)"), R(x0, top, x1 - x0, gh))
        if self.piece:
            x0, x1 = x(self.piece[0]), x(self.piece[1])
            snap.append_color(C("rgba(53,132,228,0.35)"), R(x0, top, x1 - x0, gh))
        # how much the picture changes, on a square-root scale, so the small changes (camera moving) show
        # as well as the cuts
        n = len(self.bins)
        if n and self.end > self.origin:
            step = (self.end - self.origin) / n
            low, high = C("#5d87b8"), C("#f5a623")
            for i, s in enumerate(self.bins):
                if s > 0.0005:
                    t0 = self.origin + i * step
                    x0, x1 = x(t0), x(t0 + step)
                    h = max(1.0, math.sqrt(min(1.0, s)) * gh)
                    snap.append_color(high if s >= self.threshold else low, R(x0, H - h, max(1.0, x1 - x0), h))
        y = H - math.sqrt(self.threshold) * gh
        snap.append_color(C("rgba(255,255,255,0.6)"), R(0, y, W, 1))
        # the parts cut off the clip, dim as on the timeline
        x_in, x_out = x(tl.trim_in), x(tl._trim_t("out"))
        shade = C("rgba(0,0,0,0.6)")
        snap.append_color(shade, R(0, 0, x_in, H))
        snap.append_color(shade, R(x_out, 0, W - x_out, H))
        for i, (t, kind) in enumerate(self.cuts):
            cx = round(x(self._shown_t(i)))
            if i == self.selected:  # a white glow around it
                snap.append_color(C("rgba(255,255,255,0.28)"), R(cx - 6, 0, 13, H))
                snap.append_color(C("white"), R(cx - 6, 0, 13, 13))
            if kind == "off":
                dash = C("rgba(200,200,200,0.55)")
                for yy in range(top, H, 6):
                    snap.append_color(dash, R(cx, yy, 1, 3))
                snap.append_color(C("#8a8a8a"), R(cx - 4, 2, 9, 9))
                snap.append_color(C("#1b1b1b"), R(cx - 3, 3, 7, 7))
            else:
                color = C("#4fd1ff") if kind == "manual" else C("#ffd400")
                snap.append_color(C("black"), R(cx - 2, 0, 4, H))
                snap.append_color(color, R(cx - 1, 0, 2, H))
                snap.append_color(color, R(cx - 4, 2, 9, 9))
        if self.hover_x is not None and self.drag is None:
            snap.append_color(C("rgba(255,255,255,0.8)"), R(self.hover_x - 0.5, 0, 1, H))


class CutFrames(Gtk.Widget):
    """ in the Split tab, under the picture: the three frames before a split point and the three from it on,
    with a line where it cuts, so it can be checked (and moved) frame by frame. The side the playhead is on,
    the piece being looked at, is shaded, with an arrow from the cut along it. """
    GAP, SEP = 4, 16  # between frames; between the two sides of the cut
    ARROW = 12        # px under the captions for the arrow
    PAD = 5           # px the shading reaches beyond the frames

    def __init__(self):
        super().__init__()
        self.set_hexpand(True)
        self.set_size_request(200, 124)
        self.aspect = 16 / 9
        self.title = ""
        self.frames = []  # [(texture, None while it comes, or False: none, outside the video; caption; cut off?)]
        self.note = ""
        self.side = 0     # the side the playhead is on: -1 the frames before the cut, 1 those from it on

    def show_frames(self, title, frames, side=0):
        self.title, self.frames, self.note, self.side = title, frames, "", side
        self.queue_draw()

    def set_side(self, side):
        if side != self.side:
            self.side = side
            self.queue_draw()

    def show_note(self, note):
        self.title, self.frames, self.note = "", [], note
        self.queue_draw()

    def _text(self, snap, text, x, y, w, bold=False, color="#ddd"):
        layout = self.create_pango_layout(None)
        markup = GLib.markup_escape_text(text)
        layout.set_markup("<small>{}</small>".format("<b>{}</b>".format(markup) if bold else markup), -1)
        layout.set_ellipsize(Pango.EllipsizeMode.END)
        layout.set_width(int(max(10, w) * Pango.SCALE))
        tw, th = layout.get_pixel_size()
        snap.save()
        snap.translate(P(x + max(0, (w - tw) / 2), y))
        snap.append_layout(layout, C(color))
        snap.restore()
        return th

    def do_snapshot(self, snap):
        W, H = self.get_width(), self.get_height()
        snap.append_color(C("#161616"), R(0, 0, W, H))
        if not self.frames:
            if self.note:
                self._text(snap, self.note, 12, H / 2 - 8, W - 24, color="#aaa")
            return
        th = self._text(snap, self.title, 12, 4, W - 24, bold=True)
        n, half = len(self.frames), len(self.frames) // 2
        cap, pad = 16, self.PAD
        h = H - th - 10 - cap - self.ARROW
        w = h * self.aspect
        room = W - 24 - 2 * pad - (n - 2) * self.GAP - self.SEP
        if n * w > room:
            w = room / n
            h = w / self.aspect
        total = n * w + (n - 2) * self.GAP + self.SEP
        x0 = (W - total) / 2
        xs = [x0 + i * (w + self.GAP) + (self.SEP - self.GAP if i >= half else 0) for i in range(n)]
        y = th + 8
        cx = xs[half] - self.SEP / 2  # the cut
        if self.side:
            # behind the side the playhead is on: shading around its frames and captions, and an arrow from
            # the cut to its far end
            left, right = (xs[0] - pad, cx - 3) if self.side < 0 else (cx + 3, xs[-1] + w + pad)
            snap.append_color(C("rgba(53,132,228,0.22)"), R(left, y - pad, right - left, h + cap + self.ARROW + pad))
            ay = y + h + cap + self.ARROW / 2
            tip = left + 4 if self.side < 0 else right - 4
            arrow = C("#8fbef5")
            snap.append_color(arrow, R(min(cx, tip), ay - 1, abs(tip - cx), 2))
            for turn in (45, -45):  # the head: two short bars meeting at the tip
                snap.save()
                snap.translate(P(tip, ay))
                snap.rotate(turn if self.side > 0 else 180 - turn)
                snap.append_color(arrow, R(-7, -1, 8, 2))
                snap.restore()
        snap.append_color(C("black"), R(cx - 2, y - 4, 4, h + 8))
        snap.append_color(C("#ffd400"), R(cx - 1, y - 4, 2, h + 8))
        for i, (texture, caption, cut) in enumerate(self.frames):
            ScrubPreview._frame(snap, texture, xs[i], y, w, h, cut)
            self._text(snap, caption, xs[i], y + h + 2, w, bold=i == half, color="#ddd" if i == half else "#999")


class PieceItem(GObject.Object):
    """ one piece in the Split tab's list (the list only makes rows for the pieces on screen) """
    def __init__(self, piece):
        super().__init__()
        self.piece = piece
        self.number = 0


class SplitAnalysis:
    """ the search for scene cuts in a stretch of one video: one ffmpeg pass filling a SplitData. It goes on
    while other clips are shown,
    and can be stopped part way and carried on later. The clips made from the pieces share it (they are of
    the same file); `users` are the SplitStates told how it goes. """
    BINS = 1200

    def __init__(self, app, clip, lo, end):
        """ lo..end: the stretch to search; an end of None is the video's real end """
        self.app, self.caps = app, app.caps
        self.src = clip_source(clip)
        self.fps = float(clip.fps or 30)
        self.lo, self.end = lo, end
        self.duration = end if end is not None else clip.duration  # where the stretch ends
        self.data = SplitData(self.BINS)
        self.data.set_duration(self.duration, lo)
        self.job = None
        self.done = False   # searched to the end of the stretch
        self.error = None   # why the search failed
        self.users = []
        self.closed = False

    @property
    def running(self):
        return self.job is not None

    def _within(self, lo, end):
        eps = 0.5 / self.fps
        return lo >= self.lo - eps and (self.end is None or (end is not None and end <= self.end + eps))

    def covers(self, lo, end):
        """ whether lo..end has been searched through (an end of None: to the video's end) """
        return self.done and self._within(lo, end)

    def resumable(self, lo, end):
        """ whether a search stopped part way can carry on and cover lo..end """
        return not self.done and not self.running and self.error is None and self._within(lo, end)

    def start(self):
        """ search, on from where a stopped search got to """
        if self.running or self.done or self.closed:
            return
        self.error = None
        self.job = Job(name="scene analysis")
        threading.Thread(target=self._run, args=(self.job,), daemon=True, name="split-analysis").start()
        self._tell()

    def cancel(self):
        if self.job is not None:
            self.job.cancel()

    def _run(self, job):
        times = self.data.times
        after = times[-1] if times else None  # carrying on: the frame read last (read again, and dropped)
        span = (self.lo if after is None else after, self.end)
        err = None
        try:
            if not self.app.caps_known.wait(120) or not self.caps.ok:
                raise UserError("ffmpeg isn't working, so the video can't be searched.")

            def batch(scores, pics, keys):  # in this thread: the window only gets the small results
                if after is not None:
                    scores = [(t, s) for t, s in scores if t > after + 1e-6]
                    pics = [(t, d) for t, d in pics if t > after + 1e-6]
                    keys = [k for k in keys if k > after + 1e-6]
                new = self.data.add(scores, pics, keys)
                idle(self._progress, job, new)
            scene_scores(self.caps, self.src, job, batch, span=span)
            if self.end is None and self.data.times:  # the real length, and the graph scaled to it
                self.data.set_duration(max(self.src['duration'] or 0.0, self.data.times[-1] + 1 / self.fps))
        except Cancelled:
            err = "stopped"
        except UserError as e:
            err = e
        except Exception as e:
            report_exception(*sys.exc_info(), context="scene analysis")
            err = UserError(str(e))
        idle(self._finished, job, err)

    def _progress(self, job, new_pics):
        if job is self.job and not self.closed:
            self._tell(new_pics)

    def _finished(self, job, err):
        if job is not self.job or self.closed:
            return
        self.job = None
        if err is None:
            self.done = True
            if self.end is None:
                self.duration = self.data.duration
        elif err != "stopped":
            self.error = err
        self._tell(final=True)

    def _tell(self, new_pics=(), final=False):
        for st in list(self.users):
            st.analysis_changed(new_pics, final)

    def stop(self):
        """ for good: nobody uses it any more """
        self.closed = True
        if self.job is not None:
            self.job.cancel()


class SplitState:
    """ a clip's split points and what is to be done with the pieces between them: what its Split tab
    (SplitTab, `view` while shown) shows. It outlives the tab, so a search and the saving of pieces go on
    while other clips are shown. A worker works out the cuts and pieces from the search's scores (which
    can be many); saving runs in a thread of its own. """

    def __init__(self, main, clip, analysis=None):
        self.main, self.app, self.caps, self.clip = main, main.app, main.app.caps, clip
        self.analysis = None
        self.threshold, self.min_len = 0.30, 1.0
        self.manual = []      # split points placed by hand, or moved there
        self.off = set()      # found cuts left out (to the ms)
        self.moved = set()    # found cuts moved elsewhere: left out where they were, and not shown there
        self.skipped = set()  # pieces not wanted, as (start, end) to the ms
        self.selected = None  # the time of the selected split point (as in cuts)
        # worked out by the cut worker: the split points [(time, kind)] (as shown: the same list as cuts),
        # and the pieces between them
        self.cuts, self.shown, self.pieces = [], [], []
        self.compute_gen = 0
        self.recompute_timer = None
        self.cut_worker = LatestOnly("split-cuts")
        # exporting the pieces as files
        self.save_job = None
        self.partials = set()    # unfinished and temporary files, removed when exporting stops
        self.result_paths = []
        self.status = {}         # piece -> how saving it is going
        self.save_fraction = 0.0
        self.save_note = ""      # how exporting went
        self.closing = False
        self.view = None
        self.shown_once = False  # the Split tab has shown it: the search started then, by itself
        if analysis is not None:
            self.use_analysis(analysis)
        clip.listen(self._on_clip_event)
        self.schedule_recompute(0)

    @staticmethod
    def key(piece):
        return round(piece[0], 3), round(piece[1], 3)

    def _on_clip_event(self, clip, what):
        if what is ClipEvent.EDIT:  # perhaps a new trim: the pieces are of the kept part
            self.schedule_recompute(80)
            if self.view is not None:
                self.view.update_search()

    def tell(self, what, *args):
        if self.view is not None:
            getattr(self.view, what)(*args)

    # ----- the search

    def bounds(self):
        """ (start, end) of what is split: the clip's kept part """
        c = self.clip
        return c.trim_in, (c.trim_out if c.trim_out is not None else c.duration)

    def searched(self):
        """ whether the kept part has been searched through """
        return self.analysis is not None and self.analysis.covers(self.clip.trim_in, self.clip.trim_out)

    def use_analysis(self, a):
        old = self.analysis
        if old is a:
            return
        if old is not None:
            if self in old.users:
                old.users.remove(self)
            if not old.users:
                old.stop()
        self.analysis = a
        if a is not None:
            a.users.append(self)

    def find(self):
        """ search the kept part for cuts: carry on with a search stopped part way, or start a new one """
        c, a = self.clip, self.analysis
        if a is not None and a.running:
            return
        if a is None or not a.resumable(c.trim_in, c.trim_out):
            a = SplitAnalysis(self.app, c, c.trim_in, c.trim_out)
            self.use_analysis(a)
        a.start()

    def stop_finding(self):
        if self.analysis is not None:
            self.analysis.cancel()

    def analysis_changed(self, new_pics, final):
        self.tell("analysis_changed", new_pics, final)
        self.schedule_recompute(0 if final else 300)

    # ----- working out the cuts and pieces

    def set_params(self, threshold=None, min_len=None):
        if threshold is not None:
            self.threshold = threshold
        if min_len is not None:
            self.min_len = min_len
        self.schedule_recompute(60)

    def schedule_recompute(self, delay):
        if self.closing:
            return
        if self.recompute_timer:
            GLib.source_remove(self.recompute_timer)
        self.recompute_timer = GLib.timeout_add(delay, self._recompute)

    def _recompute(self):
        """ ask the worker for the cuts and pieces with the current settings """
        self.recompute_timer = None
        if self.closing or self.save_job is not None:  # (the pieces being saved stay as they are till then)
            return False
        self.compute_gen += 1
        lo, end = self.bounds()
        params = dict(gen=self.compute_gen, threshold=self.threshold, min_len=self.min_len,
                      manual=tuple(self.manual), off=frozenset(self.off), moved=frozenset(self.moved), lo=lo, end=end,
                      data=self.analysis.data if self.analysis is not None else None)
        self.cut_worker.request(lambda job: self._compute(**params))
        return False

    def _compute(self, gen, threshold, min_len, manual, off, moved, lo, end, data):
        """ in the cut worker: the cuts and the pieces between them """
        times, scores = data.snapshot()[:2] if data is not None else ([], [])
        manual = [t for t in manual if lo < t < end]
        found = propose_cuts(times, scores, threshold, min_len, end, manual, start=lo)
        cuts = sorted([(t, "off" if round(t, 3) in off else "auto") for t, s in found if round(t, 3) not in moved] +
                      [(t, "manual") for t in manual])
        bounds = [lo] + sorted({t for t, k in cuts if k in ("auto", "manual") and lo < t < end}) + [end]
        pieces = [(a, b) for a, b in zip(bounds, bounds[1:]) if b > a]
        idle(self._cuts_ready, gen, cuts, pieces)

    def _cuts_ready(self, gen, cuts, pieces):
        if gen != self.compute_gen or self.closing:
            return  # settings changed since; a newer answer is coming
        self.cuts, self.shown, self.pieces = cuts, cuts, pieces
        self.tell("cuts_changed")

    # ----- moving the split points

    def index(self, t):
        """ the index in cuts of the split point at t (to the ms), or None """
        if t is None:
            return None
        k = round(t, 3)
        return next((i for i, (ct, kind) in enumerate(self.cuts) if round(ct, 3) == k), None)

    def snap(self, t):
        """ the frame nearest t: one the search read, or else on the frame rate's grid """
        fps = float(self.clip.fps or 30)
        times = self.analysis.data.times if self.analysis is not None else []  # (only ever appended to)
        if times and times[0] - 1 / fps <= t <= times[-1] + 1 / fps:
            k = bisect.bisect_left(times, t)
            near = [i for i in (k - 1, k) if 0 <= i < len(times)]
            return times[min(near, key=lambda i: abs(times[i] - t))]
        return round(t * fps) / fps

    def step(self, t, n):
        """ the frame n frames after the one at t (before it when n < 0) """
        fps = float(self.clip.fps or 30)
        times = self.analysis.data.times if self.analysis is not None else []
        if times:
            k = bisect.bisect_left(times, t - 0.5 / fps)
            if k < len(times) and abs(times[k] - t) < 0.5 / fps and 0 <= k + n < len(times):
                return times[k + n]
        return t + n / fps

    def _clamp(self, t):
        """ the frame at about t, leaving each side of it at least SPLIT_MIN of the kept part """
        lo, end = self.bounds()
        t = self.snap(min(max(t, lo + SPLIT_MIN), end - SPLIT_MIN))
        while t < lo + SPLIT_MIN - 1e-6 and t < end:
            t = self.step(t, 1)
        while t > end - SPLIT_MIN + 1e-6 and t > lo:
            t = self.step(t, -1)
        return t

    def place(self, t):
        """ a split point at the frame at about t, selected; False when that is too near an end """
        lo, end = self.bounds()
        t = self.snap(t)
        if not lo + SPLIT_MIN - 1e-6 <= t <= end - SPLIT_MIN + 1e-6:
            return False
        i = self.index(t)
        if i is not None:  # one is there already: selected (and used, if it was left out)
            self.off.discard(round(t, 3))
            self.selected = self.cuts[i][0]
        else:
            self.manual.append(t)
            self.selected = t
        self._changed()
        return True

    def toggle(self, i):
        """ leave out the found cut i (or use it again), or remove it if it was placed by hand """
        t, kind = self.cuts[i]
        if kind == "manual":
            self.manual = [m for m in self.manual if abs(m - t) > 1e-6]
            if self.selected is not None and abs(self.selected - t) < 1e-6:
                self.selected = None
        elif round(t, 3) in self.off:
            self.off.discard(round(t, 3))
        else:
            self.off.add(round(t, 3))
        self._changed()

    def move(self, i, t):
        """ move split point i to the frame at about t: it is then one placed by hand. Returns where it went """
        old, kind = self.cuts[i]
        t = self._clamp(t)
        if abs(t - old) < 1e-6:
            return old
        if kind == "manual":
            self.manual = [m for m in self.manual if abs(m - old) > 1e-6]
        else:
            self.off.add(round(old, 3))
            self.moved.add(round(old, 3))
        self.manual.append(t)
        self.selected = t
        # shown there at once; the worker catches up
        self.cuts = list(self.cuts)
        self.shown = list(self.shown)
        self.cuts[i] = self.shown[i] = (t, "manual")
        self._changed()
        return t

    def nudge(self, frames):
        """ move the selected split point a number of frames; returns where it went, or None """
        i = self.index(self.selected)
        if i is None:
            return None
        return self.move(i, self.step(self.cuts[i][0], frames))

    def _changed(self):
        self.schedule_recompute(0)
        self.tell("cuts_changed")

    def reset_points(self):
        """ the clip was split at them: they are its ends now """
        self.manual, self.off, self.moved, self.skipped = [], set(), set(), set()
        self.selected = None
        self.schedule_recompute(0)

    # ----- what is made of the pieces

    def kept(self):
        return [p for p in self.pieces if self.key(p) not in self.skipped]

    def set_skipped(self, piece, skipped):
        if skipped:
            self.skipped.add(self.key(piece))
        else:
            self.skipped.discard(self.key(piece))
        self.tell("update_make")

    def can_make(self, files=False):
        """ (whether the pieces can be made into clips now, or with files exported; why not) """
        kept = self.kept()
        if self.save_job is not None:
            return False, "Exporting the pieces…"
        if not kept:
            return False, "Tick a piece to keep"
        if len(self.pieces) < 2 and len(kept) == len(self.pieces):
            return False, "There is nothing to split: find the scene cuts, or place a split point"
        if self.main.render_job is not None:
            return False, "Not while the video is being made"
        if files and not (self.caps.checked and self.caps.ok):
            return False, "Waiting for ffmpeg…"
        return True, None

    def make_clips(self):
        """ each piece kept becomes a clip in the list, in this clip's place """
        ok, why = self.can_make()
        if ok:
            self.main.break_clip(self.clip, self.kept())

    def piece_targets(self, out):
        """ [(piece, path)] of the pieces kept: the video's file name `out` with -part-0001… before its type """
        kept = self.kept()
        digits = max(4, len(str(len(kept))))
        stem, ext = os.path.splitext(out)
        return [(p, "{}-part-{:0{}d}{}".format(stem, n, digits, ext)) for n, p in enumerate(kept, 1)]

    def piece_clip(self, piece):
        """ a copy of the clip (not in the list) with just this piece of it kept """
        c, (a, b) = self.clip, piece
        n = c.snapshot()
        full = c.trim_out if c.trim_out is not None else c.duration
        n.trim_in, n.trim_out = a, c.trim_out if b >= full - 1e-6 else b
        return n

    def start_export(self, ram_ok=False):
        """ save each piece kept as a video of its own, made as Export Video would make it: with the clip's
        crop, turn, stabilization… and the window's settings (size, frame rate, quality, file type, sound,
        HDR), named after the video's file name """
        ok, why = self.can_make(files=True)
        if not ok:
            return
        main = self.main
        got = main.collect_settings()
        if not got:
            return
        s, out = got
        if s.codec == COPY_CODEC:
            main.ask_reencode("the pieces are cut out of it, and cutting on the exact frame needs re-encoding",
                              lambda: self.start_export(ram_ok))
            return
        why = main.codec_problem(s.codec)
        if why:
            message_dialog(main, "Can't use this codec", why + " Choose another codec.")
            return
        targets = self.piece_targets(out)
        sources = {c.path for c in main.clips}
        if any(os.path.abspath(t) in sources for p, t in targets):
            message_dialog(main, "That would replace a video", "A piece would be saved over one of the videos in "
                           "the list. Choose another name for the video.")
            return
        s.hdr, note = hdr_plan(self.caps, [self.clip.color], main.hdr_switch.get_active())
        if note:
            log(note)
        try:
            parts_dir = session_dir("parts")
            clips = [self.piece_clip(p) for p, t in targets]
            parts = [part_spec(self.caps, c, s, parts_dir, whole=self.clip) for c in clips]
            for c, p in zip(clips, parts):  # each piece with the subtitles of its own part of the video
                p['subtitles'] = subtitle_tracks([c])
            if any(p['subtitles'] for p in parts):
                subtitle_codec(self.caps)
        except (UserError, OSError) as e:
            message_dialog(main, "Can't start", str(e), getattr(e, "details", None))
            return
        if not ram_ok:
            # one piece at a time is in RAM: its part; and the motion data, which is the whole clip's
            need = max([estimate_part_bytes(self.caps, c, s)
                        for c, p in zip(clips, parts) if not os.path.exists(p['out'])] or [0])
            if any(p['analysis'] and p['analysis']['kind'] == 'motion' for p in parts):
                need += 3000 * float(self.clip.fps or 30) * self.clip.effective_duration
            warning = ram_warning(need, 0, os.path.dirname(session_dir()))
            if warning:
                message_dialog(main, "This may not fit in RAM", warning, kind="warning",
                               buttons=[("Cancel", None, None), ("Start anyway", "go", "suggested")],
                               on_response=lambda r: r == "go" and self.start_export(ram_ok=True))
                return
        exist = [t for p, t in targets if os.path.exists(t)]
        if exist:
            message_dialog(main, "Replace existing files?", "{} of the pieces already exist{} ({}). Replace {}?"
                           .format(len(exist), "s" if len(exist) == 1 else "", os.path.basename(exist[0]) +
                                   (", …" if len(exist) > 1 else ""), "it" if len(exist) == 1 else "them"),
                           kind="question", buttons=[("Cancel", False, None), ("Replace", True, "destructive")],
                           on_response=lambda r: r and self._export(targets, parts, s))
            return
        self._export(targets, parts, s)

    def _export(self, targets, parts, s):
        if self.save_job is not None or self.main.render_job is not None:
            return
        remove_stale_partials(os.path.dirname(targets[0][1]))
        self.save_job = Job(name="split")
        self.result_paths = []
        self.save_fraction = 0.0
        self.status = {p: "waiting…" for p, t in targets}
        self.save_note = "Exporting {} piece{}…".format(len(targets), "" if len(targets) == 1 else "s")
        self.tell("save_changed")
        self.main.on_clips_changed()  # (Export Video waits till this is done)
        threading.Thread(target=self._export_thread, args=(self.save_job, targets, parts, s),
                         daemon=True, name="split").start()

    def _export_thread(self, job, targets, parts, s):
        """ each piece in turn: encoded as Export Video encodes a clip (if it is stabilized, the whole clip's
        motion is analyzed first, once: the pieces share it), then made into the finished file as Export
        Video joins the clips """
        err = None
        total = sum(p['duration'] for p in parts) or 1.0
        done = 0.0
        pid = os.getpid()
        try:
            for (piece, target), part in zip(targets, parts):
                job.check()
                length = part['duration']
                spec = part['analysis']
                if spec and not os.path.exists(spec['trf']):
                    what = "tracking the object" if spec['kind'] == 'track' else "analyzing motion"
                    run_analysis(self.caps, spec, job, lambda f, piece=piece, what=what: idle(
                        self._piece_status, piece, "{} {} %".format(what, int(f * 100))))
                if part['moves'] and not os.path.exists(part['out']):
                    write_stab_moves(self.caps, part['moves'], job)
                encoded = part['out']
                if not os.path.exists(encoded):  # (unless Export Video made this very part already)
                    encoded = "{}.tmp-{}.mkv".format(part['out'][:-4], pid)
                    self.partials.add(encoded)
                    if shutil.disk_usage(os.path.dirname(encoded)).free < 32 * 2**20:
                        raise UserError(ram_full_message())
                    job.run_progress(part['cmd'][:-1] + [encoded], length,
                                     lambda f, piece=piece, length=length, done=done:
                                     idle(self._export_progress, piece, f, (done + f * length) / total),
                                     background=True)
                idle(self._piece_status, piece, "finishing…")
                folder, name = os.path.split(target)
                stem, ext = os.path.splitext(name)
                partial = os.path.join(folder, ".{}.partial-{}{}".format(stem, pid, ext))
                listing = os.path.join(session_dir(), "split-{}.txt".format(self.clip.id))
                self.partials.update((partial, listing))
                write_concat_list(listing, [encoded])
                subs = []
                for k, track in enumerate(part.get('subtitles', ())):
                    path = os.path.join(session_dir(), "split-{}-subtitles-{}.srt".format(self.clip.id, k))
                    self.partials.add(path)
                    write_subtitle_track(path, track, [0.0])
                    subs.append((path, track['lang'], track['title'], track['default']))
                job.run_progress(join_command(self.caps, s, listing, partial, subs=subs), length, lambda f: None,
                                 background=True)
                os.replace(partial, target)
                self.partials.discard(partial)
                self.remove_partials()  # the encoded piece and the list: RAM is precious
                done += length
                idle(self._piece_saved, piece, target)
        except Cancelled:
            err = "cancelled"
        except UserError as e:
            err = e
        except OSError as e:
            err = UserError("Couldn't export the pieces: {}".format(e.strerror or e))
        except Exception as e:
            report_exception(*sys.exc_info(), context="split")
            err = UserError(str(e))
        finally:
            self.remove_partials()
        idle(self._save_done, err, len(targets))

    def remove_partials(self):
        for p in list(self.partials):
            try:
                os.remove(p)
            except OSError:
                pass
            self.partials.discard(p)

    def _piece_status(self, piece, text):
        self.status[piece] = text
        self.tell("piece_status", piece, text)

    def _export_progress(self, piece, f, overall):
        self._piece_status(piece, "{} %".format(int(f * 100)))
        self._set_fraction(overall)

    def _set_fraction(self, f):
        self.save_fraction = f
        self.tell("save_changed")

    def _piece_saved(self, piece, target):
        self.result_paths.append(target)
        self._piece_status(piece, "✓ saved")

    def _save_done(self, err, count):
        self.save_job = None
        if self.closing:
            return
        for piece, text in list(self.status.items()):  # an unfinished piece was removed
            if text != "✓ saved":
                self.status.pop(piece)
        saved = len(self.result_paths)
        if err == "cancelled":
            self.save_note = "Stopped. {} of {} pieces were exported.".format(saved, count)
        elif err is not None:
            self.save_note = "Failed: {}".format(str(err).splitlines()[0] if str(err) else "error")
            message_dialog(self.main, "The pieces couldn't be exported", str(err), getattr(err, "details", None))
        else:
            self.save_note = "Exported {} piece{}.".format(saved, "" if saved == 1 else "s")
            if not self.main.is_active() or (self.app.split_only and self.app.from_nautilus):
                self.app.notify("Video split", "{} pieces of {}".format(saved, os.path.basename(self.clip.path)))
        self.tell("save_changed")
        self.main.on_clips_changed()  # (Export Video can go again)
        self.schedule_recompute(0)  # (held while saving)

    def cancel_save(self):
        if self.save_job is not None:
            self.save_job.cancel()

    def dispose(self):
        """ the clip is gone: stop everything """
        self.closing = True
        self.view = None
        self.clip.unlisten(self._on_clip_event)
        if self.recompute_timer:
            GLib.source_remove(self.recompute_timer)
            self.recompute_timer = None
        self.cut_worker.stop()
        self.cancel_save()
        self.use_analysis(None)


class SplitTab:
    """ the Split tab of a clip's panel (ClipEditor): finds the scene cuts in the clip's kept part, lets the
    split points be placed and moved frame by frame, and makes the pieces between them into clips in the
    list, or saves them as video files. What it shows is the clip's SplitState, which outlives it. Its
    widgets: `strip` and `graph` go above the timeline, `page` beside it (its settings and pieces scroll
    in `scroller`; the Make buttons stay below). """
    SMALL_KEEP = 400  # list thumbnails kept as textures
    FRAME_PX = 240    # how high the frames either side of a split point are fetched

    def __init__(self, ed, state):
        self.ed, self.st, self.app = ed, state, ed.app
        clip = ed.clip
        self.items = {}     # piece -> PieceItem
        self.bound = {}     # piece -> the row showing it
        self.pieces = []    # as the list has them
        self.splicing = False
        self.syncing = False
        self.small = FrameCache(self.SMALL_KEEP)
        self.thumb_jobs = {}
        self.frames = FrameCache(48, "split-frames-{}".format(clip.id), cancel_superseded=True)
        self.hover = None     # the split point under the pointer (its index): its frames are shown meanwhile
        self.select_joined = None  # (start, end) of a piece being joined: selected in the list once it is there
        self.refocus = False  # the list had the focus as its pieces changed: it gets it back (cuts_changed)
        self.shown_at = None  # (time, title) the frames shown are around
        self.graph = CutGraph(ed.timeline, self)
        self.strip = CutFrames()
        self.strip.aspect = clip.vw * float(clip.vsar) / clip.vh
        self.page = self._build_page()
        state.view = self
        self.analysis_changed((), True)
        self.cuts_changed()
        self.save_changed()
        if not state.shown_once:  # shown for the first time: look for the cuts straight away
            state.shown_once = True
            if not state.searched():
                state.find()

    # ----- layout

    def _build_page(self):
        ed, st = self.ed, self.st
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6, margin_start=12, margin_end=12,
                      margin_bottom=12, margin_top=6)
        self.trim_slot = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6)  # the Trim section goes here
        box.append(self.trim_slot)
        ed._sections = 1  # (each section below gets a line above it)

        # finding the cuts
        self.find_btn = Gtk.Button(label="Find Scene Cuts")
        self.find_btn.connect("clicked", lambda *_: st.find())
        self.stop_btn = Gtk.Button(label="Cancel", visible=False, tooltip_text="Stop looking. The cuts found so "
                                   "far are kept, and the search can carry on from there later.")
        self.stop_btn.connect("clicked", lambda *_: st.stop_finding())
        ed._section(box, "Scene Cuts", end=[self.find_btn, self.stop_btn], help=(
            "Finding the cuts reads the kept part of the clip once, from start to end, and proposes a split "
            "point at each change of scene.\n\n"
            "Above the timeline: yellow, a cut found; blue, a split point placed by hand; dashed, left out. "
            "Click a split point to see the frames either side of it, then drag it or press ← and → to move "
            "it a frame (Shift: 10). Double-click it or press Delete to leave a found cut out (and again to "
            "use it) or to remove one placed by hand. Click anywhere else above the timeline, or press S, "
            "to place one."))
        self.find_bar = Gtk.ProgressBar(visible=False)
        box.append(self.find_bar)
        self.find_note = label("", css="hint", wrap=True)
        box.append(self.find_note)
        g = ed._grid(box)
        self.threshold_scale = Gtk.Scale.new_with_range(Gtk.Orientation.HORIZONTAL, 5, 100, 1)
        self.threshold_scale.set_value(round(st.threshold * 100))
        self.threshold_scale.set_hexpand(True)
        self.threshold_scale.set_draw_value(True)
        if hasattr(self.threshold_scale, "set_format_value_func"):  # GTK 4.10
            self.threshold_scale.set_format_value_func(lambda s, v: "{:.0f} %".format(v))
        self.threshold_scale.set_tooltip_text("How much the picture must change for a cut. Lower finds more "
                                              "(also camera pans and flashes); higher only clear changes of scene")
        self.threshold_scale.connect("value-changed", lambda s: st.set_params(threshold=s.get_value() / 100))
        self.min_spin = TimeBox(0.1, 600, st.min_len, lambda: st.set_params(min_len=self.min_spin.get_value()),
                                lambda: (float(self.ed.clip.fps or 30), None), length=True, step=0.5, digits=1,
                                width=5)
        self.min_spin.set_tooltip_text("Cuts closer together than this are skipped (the clearer one is kept)")
        g.attach(label("Change"), 0, 0, 1, 1)
        g.attach(self.threshold_scale, 1, 0, 1, 1)
        self.min_label = label("")
        g.attach(self.min_label, 0, 1, 1, 1)
        g.attach(self.min_spin, 1, 1, 1, 1)
        self.units_changed()

        # the pieces: a list view, which only makes rows for the pieces on screen (there can be thousands),
        # taking the room left; what to make of them below it
        outer, box = box, Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6, vexpand=True)
        outer.append(box)
        # "N · M kept": as wide whatever the numbers, so ticking pieces doesn't change the side bar's width
        self.pieces_title = label("", xalign=1.0, css="hint", width_chars=18, max_width_chars=18,
                                  ellipsize=Pango.EllipsizeMode.START)
        ed._section(box, "Pieces", end=[self.pieces_title], help=(
            "Click a piece to see the frames either side of the split point it starts at; then ← and → move "
            "that split point a frame (Shift: 10), as they do above the timeline.\n\n"
            "The arrows at the right of a piece join it with the piece before it (up) or after it (down): "
            "the split point between them is left out, or removed if it was placed by hand."))
        self.store = Gio.ListStore.new(PieceItem)
        self.selection = Gtk.SingleSelection(model=self.store, autoselect=False, can_unselect=True)
        self.selection.connect("notify::selected-item", lambda *_: self._piece_selected())
        factory = Gtk.SignalListItemFactory()
        factory.connect("setup", self._row_setup)
        factory.connect("bind", self._row_bind)
        factory.connect("unbind", self._row_unbind)
        self.piece_view = Gtk.ListView(model=self.selection, factory=factory)
        # (before the list's own keys and the panel's, which would move the playhead)
        keys = Gtk.EventControllerKey(propagation_phase=Gtk.PropagationPhase.CAPTURE)
        keys.connect("key-pressed", self._list_key)
        self.piece_view.add_controller(keys)
        sw = Gtk.ScrolledWindow(hscrollbar_policy=Gtk.PolicyType.NEVER, vexpand=True, height_request=130)
        sw.set_child(self.piece_view)
        frame = Gtk.Frame(vexpand=True)
        frame.set_child(sw)
        box.append(frame)

        # pinned below the part that scrolls, so the buttons are always in sight
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6, margin_start=12, margin_end=12,
                      margin_bottom=12)
        box.append(Gtk.Separator())
        ed._sections = 0  # (the separator above is its line)
        ed._section(box, "Make")
        # the buttons, or while saving how far it is: as wide either way, and whatever the number of clips
        # (when they are the widest thing in the side bar, it would change width with them)
        self.foot = Gtk.Stack()
        ready, saving = Gtk.Box(spacing=6), Gtk.Box(spacing=6)
        self.export_btn = Gtk.Button(label="Export Separate Clips")
        self.export_btn.connect("clicked", lambda *_: st.start_export())
        self.make_btn = Gtk.Button(label="Make Clips", css_classes=["suggested-action"])
        self.make_btn.get_child().set_width_chars(len("Make 999 Clips"))
        self.make_btn.connect("clicked", lambda *_: st.make_clips())
        for w in (self.export_btn, Gtk.Box(hexpand=True), self.make_btn):
            ready.append(w)
        self.save_bar = Gtk.ProgressBar(hexpand=True, valign=Gtk.Align.CENTER)
        self.cancel_btn = Gtk.Button(label="Cancel")
        self.cancel_btn.connect("clicked", lambda *_: st.cancel_save())
        saving.append(self.save_bar)
        saving.append(self.cancel_btn)
        self.foot.add_named(ready, "ready")
        self.foot.add_named(saving, "saving")
        box.append(self.foot)
        note = Gtk.Box(spacing=6)
        self.make_note = label("", css="hint", wrap=True, hexpand=True, max_width_chars=20)
        # (not scrolled: asking only for a narrow width, it wraps rather than widening the side bar)
        note.append(self.make_note)
        self.folder_btn = Gtk.Button(label="Show in Folder", visible=False, valign=Gtk.Align.CENTER)
        self.folder_btn.connect("clicked", lambda *_: st.result_paths and show_in_folder(st.result_paths[0], ed.main))
        note.append(self.folder_btn)
        box.append(note)
        self.busy_widgets = (self.threshold_scale, self.min_spin, self.piece_view, self.find_btn, self.graph)
        self.scroller = Gtk.ScrolledWindow(hscrollbar_policy=Gtk.PolicyType.NEVER, hexpand=False, vexpand=True)
        self.scroller.add_css_class("scroll-shade")
        self.scroller.set_child(outer)
        # hexpand off: the bar's and the gap's would pass up to the side bar, which would then take the
        # width the picture should have
        page = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, hexpand=False)
        page.append(self.scroller)
        page.append(box)
        return page

    def units_changed(self):
        """ times are to be shown the other way: see Units """
        self.min_label.set_text("Shortest piece ({})".format("frames" if Units.frames else "s"))
        self.min_spin.refresh()

    def detach(self):
        """ the panel is going: the state carries on without it """
        self.min_spin.on_change = None  # (see ClipEditor.dispose)
        if self.st.view is self:
            self.st.view = None
        self.frames.stop()
        for job in self.thumb_jobs.values():
            job.cancel()
        if self.graph in self.ed.timeline.followers:
            self.ed.timeline.followers.remove(self.graph)

    # ----- the search

    def analysis_changed(self, new_pics, final):
        a = self.st.analysis
        self.graph.set_state(*(a.data.graph_state() if a is not None else ([], 0.0, 0.0, 0.0)))
        for piece, box in list(self.bound.items()):  # rows on screen whose picture just came
            if final or round(piece[0], 3) in new_pics:
                box.pic.set_paintable(self._small_texture(piece[0]))
        self.update_search()

    def update_search(self):
        st, a = self.st, self.st.analysis
        running = a is not None and a.running
        self.stop_btn.set_visible(running)
        self.find_bar.set_visible(running)
        button = "Find Scene Cuts"
        if running:
            reached = max(a.data.reached, a.lo)
            length = max(1e-6, a.duration - a.lo)
            self.find_bar.set_fraction(min(1.0, (reached - a.lo) / length))
            note = "Looking for cuts… {} of {} read".format(fmt_time(reached - a.lo, False), fmt_time(length, False))
        elif st.searched():
            found = sum(1 for t, k in st.cuts if k != "manual") + len(st.moved)  # (a cut moved was found too)
            note = "Searched: {} cut{} found.".format(found, "" if found == 1 else "s")
            button = None
        elif a is not None and a.error is not None:
            note = "The search failed: {}".format(str(a.error).splitlines()[0] if str(a.error) else "error")
            button = "Try Again"
        elif a is not None and a.resumable(st.clip.trim_in, st.clip.trim_out):
            note = "Stopped at {}: the cuts after that aren't known yet.".format(fmt_time(a.data.reached))
            button = "Search the Rest"
        elif a is not None:
            note = "The kept part has changed since it was searched: search it again for its cuts."
        else:
            note = ("Not searched yet. Or place split points by hand: click above the timeline, or press S "
                    "at a frame.")
        self.find_btn.set_visible(button is not None and not running)
        if button:
            self.find_btn.set_label(button)
        self.find_note.set_text(note)

    # ----- the split points

    def cuts_changed(self):
        st, g = self.st, self.graph
        g.cuts = list(st.shown)
        g.threshold = st.threshold
        g.selected = st.index(st.selected)
        g.queue_draw()
        if st.pieces != self.pieces:
            # a row of the list with the focus, gone, would leave it to the first row, and the list would
            # scroll back to the top: it waits on the panel meanwhile, then goes to the piece selected
            root = self.piece_view.get_root()
            focus = root.get_focus() if root is not None else None
            if focus is not None and (focus is self.piece_view or focus.is_ancestor(self.piece_view)):
                self.ed.grab_focus()
                self.refocus = True
            self._set_pieces(st.pieces)
        self._sync_list()
        if self.select_joined is not None:
            self._select_joined()
        if self.refocus:
            # (once the list has made the rows for its new pieces: before, it can't focus one)
            GLib.idle_add(self._focus_selected, priority=GLib.PRIORITY_DEFAULT_IDLE)
        if self.ed.tab == "split":  # (kept up to date in the Edit tab too, but not shown there)
            self.ed.timeline.update(marks=[(t, k) for t, k in st.shown if k in ("auto", "manual")])
            self._refresh_frames()
        self.update_search()
        self.update_make()

    def on_select(self, i):
        st = self.st
        self.select_joined = None
        st.selected = st.cuts[i][0] if i is not None and i < len(st.cuts) else None
        self.graph.selected = st.index(st.selected)
        self.graph.queue_draw()
        if st.selected is not None:
            self.ed.seek(st.shown[i][0])  # the picture shows the first frame after it
        self._sync_list()
        self._refresh_frames()

    def on_add(self, t):
        if self.st.place(t):
            self.ed.seek(self.st.selected)

    def on_toggle(self, i):
        if i is not None and i < len(self.st.cuts):
            self.st.toggle(i)

    def on_drag(self, i, t, final):
        """ split point i dragged to about t: while dragging, its frames there are shown; let go, it moves.
        Returns the frame it is (to be) at """
        if i >= len(self.st.cuts):
            return None
        if final:
            t = self.st.move(i, t)
        else:
            t = self.st._clamp(t)
            self._show_frames_at(t, "Moving the split point to {}".format(fmt_time(t)))
        self.ed.seek(t)
        return t

    def on_nudge(self, frames):
        t = self.st.nudge(frames)
        if t is not None:
            self.ed.seek(t)

    def on_hover(self, i):
        if i != self.hover:
            self.hover = i
            self._refresh_frames()

    def place_at_playhead(self):
        """ a split point at the frame shown (S) """
        t = self.ed.clip.split_point(self.ed.position)
        if t is None or not self.st.place(t):
            self.strip.show_note("No split point placed: it would leave less than a frame or so on one side. "
                                 "Move to a frame inside the kept part.")
            return
        self.graph.grab_focus()  # so the arrow keys move it

    # ----- the frames either side of a split point

    def shown_split(self):
        """ the split point whose frames are shown above the timeline (its index), or None: the one under the
        pointer, else the one selected (where the piece selected in the list starts) """
        st = self.st
        i = self.hover if self.hover is not None and self.hover < len(st.shown) else st.index(st.selected)
        return i if i is not None and i < min(len(st.shown), len(st.cuts)) else None

    def _refresh_frames(self):
        st = self.st
        i = self.shown_split()
        if i is not None:
            t, kind = st.shown[i]
            what = {"auto": "Found cut", "off": "Found cut, left out", "manual": "Split point"}[kind]
            self._show_frames_at(t, "{} at {}  ·  the 3 frames before it | the 3 from it on".format(what, fmt_time(t)))
            return
        piece = self._selected_piece()
        if piece is not None:
            n = self.pieces.index(piece) + 1
            self._show_frames_at(piece[0], "Piece {} starts at {}".format(n, fmt_time(piece[0])))
            return
        self.shown_at = None
        self.strip.show_note("Click a split point above the timeline to see the three frames before it and the "
                             "three from it on.")

    def _show_frames_at(self, t, title):
        st, clip = self.st, self.ed.clip
        lo, end = st.bounds()
        a = st.analysis
        plain = clip.orient == (0, False)  # the search's small pictures are as recorded
        frames, wanted = [], []
        for k in (-3, -2, -1, 0, 1, 2):
            tt = st.step(t, k)
            if tt < -1e-6 or tt > clip.duration - 1e-6:
                frames.append((False, "", False))
                continue
            key = round(tt, 3)
            wanted.append((key, tt))
            tex = self.frames.get(key)
            if tex is None and plain and a is not None:
                data = a.data.pic(key)  # the search's small one, until the sharp one comes
                tex = rgb_texture(*split_thumb_size(a.src), data) if data else None
            caption = fmt_time(tt) if k == 0 else "{:+d}".format(k)
            frames.append((tex, caption, not lo - 1e-6 <= tt < end - 1e-6))
        self.strip.show_frames(title, frames, self._side(t))
        self.shown_at = (t, title)
        # all six each time: asked for the same ones again, the cache carries on rather than starting over
        self.frames.request(wanted, self.ed._preview_fetcher(self.FRAME_PX), self._frame_ready)

    def _side(self, t):
        """ the side of the split point at t the playhead is on: 1 its frame and those after, -1 before """
        return 1 if self.ed.position >= t - 0.5 / float(self.ed.clip.fps or 30) else -1

    def playhead_moved(self):
        if self.shown_at is not None:
            self.strip.set_side(self._side(self.shown_at[0]))

    def _frame_ready(self, key, tex):
        if self.shown_at is not None:
            self._show_frames_at(*self.shown_at)

    # ----- the list of pieces

    def _set_pieces(self, pieces):
        """ new pieces: the list's items are replaced (reused where a piece is unchanged); GTK then makes
        rows only for those on screen """
        old = self.pieces
        self.pieces = list(pieces)
        # only the part that differs is replaced (while the search runs, that is usually just the end)
        head = 0
        while head < min(len(old), len(pieces)) and old[head] == pieces[head]:
            head += 1
        tail = 0
        while tail < min(len(old), len(pieces)) - head and old[-1 - tail] == pieces[-1 - tail]:
            tail += 1
        gone, came = old[head:len(old) - tail], pieces[head:len(pieces) - tail]
        # As many items as there were pieces stay, each changed to the piece in its place (a split point
        # moved: the two pieces either side of it; two pieces joined: the first), and their rows show it
        # (when they are on screen). Rows on screen taken away lose the list its place: it can go back to
        # the top. So does telling it items changed (it makes their rows again).
        same = min(len(gone), len(came))
        # (all the pieces gone are taken out first: one can come back further on, as when a split point
        # goes and another comes after it, and taking it out then would lose the item just put there)
        kept = [self.store.get_item(i) for i in range(head, head + same)]
        boxes = [self.bound.pop(item.piece, None) for item in kept]
        for p in gone:
            self.items.pop(p, None)
        for p in gone[same:]:
            self.bound.pop(p, None)
        for i, item, box in zip(range(head, head + same), kept, boxes):
            item.piece, item.number = pieces[i], i + 1
            self.items[item.piece] = item
            if box is not None and box.item is item:
                self.bound[item.piece] = box
                self._fill_row(box)
        items = [PieceItem(p) for p in came[same:]]
        for i, item in enumerate(items, head + same + 1):
            item.number = i
            self.items[item.piece] = item
        self.splicing = True
        try:
            self.store.splice(head + same, len(gone) - same, items)
            self.selection.set_selected(Gtk.INVALID_LIST_POSITION)
        finally:
            self.splicing = False
        if tail and len(pieces) != len(old):  # the pieces after the change have new numbers
            for i in range(len(pieces) - tail, len(pieces)):
                item = self.items[pieces[i]]
                item.number = i + 1
                box = self.bound.get(item.piece)
                if box is not None and box.item is item:
                    self._show_title(box)
        self.graph.piece = None
        self.pieces_title.set_text("{} · {} kept".format(len(pieces), len(self.st.kept())))

    def _row_setup(self, factory, li):
        box = Gtk.Box(spacing=8, margin_top=3, margin_bottom=3, margin_start=6, margin_end=6)
        box.item, box.binding = None, False
        box.check = Gtk.CheckButton(valign=Gtk.Align.CENTER, tooltip_text="Keep this piece")
        box.check.connect("toggled", lambda b, box=box: box.item is not None and not box.binding and
                          self.st.set_skipped(box.item.piece, not b.get_active()))
        box.append(box.check)
        box.pic = Gtk.Picture(can_shrink=True, width_request=64, height_request=36)
        set_picture_fit(box.pic, cover=False)
        box.pic.add_css_class("thumb")
        box.append(box.pic)
        texts = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=1, hexpand=True, valign=Gtk.Align.CENTER)
        box.title = label("")
        box.length = label("", css="subtitle")
        texts.append(box.title)
        texts.append(box.length)
        box.append(texts)
        box.status = label("", css="subtitle")
        box.append(box.status)
        joins = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, valign=Gtk.Align.CENTER, css_classes=["join-buttons"])
        box.join_before = icon_button("go-top-symbolic", "Join with the piece before")
        box.join_after = icon_button("go-bottom-symbolic", "Join with the piece after")
        for b, before in ((box.join_before, True), (box.join_after, False)):
            b.set_focus_on_click(False)  # (the keys stay with the list)
            b.connect("clicked", lambda _b, box=box, before=before:
                      box.item is not None and self.join(box.item.piece, before))
            joins.append(b)
        box.append(joins)
        li.set_child(box)

    def _row_bind(self, factory, li):
        box, item = li.get_child(), li.get_item()
        box.item = item
        self.bound[item.piece] = box
        self._fill_row(box)

    def _fill_row(self, box):
        """ the row shows its piece (box.item.piece) """
        item = box.item
        a, b = item.piece
        box.binding = True
        box.check.set_active(self.st.key(item.piece) not in self.st.skipped)
        box.binding = False
        self._show_title(box)
        box.length.set_text(fmt_time(b - a))
        box.status.set_text(self.st.status.get(item.piece, ""))
        box.pic.set_paintable(self._small_texture(a))
        lo, end = self.st.bounds()  # (the first piece starts there, the last ends there: nothing to join with)
        box.join_before.set_sensitive(a > lo + 1e-3)
        box.join_after.set_sensitive(b < end - 1e-3)

    def _show_title(self, box):
        a, b = box.item.piece
        box.title.set_markup("<b>{}</b>  {} – {}".format(box.item.number, fmt_time(a), fmt_time(b)))

    def _row_unbind(self, factory, li):
        box = li.get_child()
        if box.item is not None and self.bound.get(box.item.piece) is box:
            del self.bound[box.item.piece]
        box.item = None

    def _selected_piece(self):
        item = self.selection.get_selected_item()
        return item.piece if item is not None else None

    def _list_key(self, ctrl, keyval, keycode, state):
        """ ← and → in the list of pieces: the split point whose frames are shown (where the piece selected
        starts) moves a frame (Shift: 10), as on the timeline. The first piece starts at none. """
        if keyval not in (Gdk.KEY_Left, Gdk.KEY_Right, Gdk.KEY_KP_Left, Gdk.KEY_KP_Right):
            return False
        i = self.shown_split()
        if i is not None:
            n = (10 if state & Gdk.ModifierType.SHIFT_MASK else 1) * (
                -1 if keyval in (Gdk.KEY_Left, Gdk.KEY_KP_Left) else 1)
            st = self.st
            self.select_joined = None
            self.ed.seek(st.move(i, st.step(st.cuts[i][0], n)))
        return True

    def join(self, piece, before):
        """ join the piece with the one before it (or after it): the split point between them is left out,
        or removed if it was placed by hand. The piece they make is selected once it is worked out. """
        st = self.st
        if piece not in self.pieces:
            return
        n = self.pieces.index(piece)
        other = n - 1 if before else n + 1
        if not 0 <= other < len(self.pieces):
            return
        t = piece[0] if before else piece[1]
        i = next((i for i, (ct, kind) in enumerate(st.cuts) if kind != "off" and abs(ct - t) < 1e-3), None)
        if i is None:
            return
        joined = (self.pieces[other][0], piece[1]) if before else (piece[0], self.pieces[other][1])
        self.select_joined = joined
        st.toggle(i)

    def _focus_selected(self):
        """ the keys go back to the list (cuts_changed), to the row of the piece selected, scrolled to (as
        little as needed); or once one is, when a piece being joined is still to come """
        root = self.ed.get_root()
        if not self.refocus or self.st.view is not self or root is None or root.get_focus() is not self.ed:
            self.refocus = False  # (the panel has gone, or the focus has been put somewhere else meanwhile)
            return False
        k = self.selection.get_selected()
        if k == Gtk.INVALID_LIST_POSITION:
            self.refocus = self.select_joined is not None
            return False
        self.refocus = False
        if hasattr(self.piece_view, "scroll_to"):  # GTK 4.12
            self.piece_view.scroll_to(k, Gtk.ListScrollFlags.FOCUS, None)  # (the row the list focuses…)
            self.piece_view.grab_focus()  # (…when it has the focus)
        else:
            box = self.bound.get(self.pieces[k])
            if box is not None and box.get_parent() is not None:
                box.get_parent().grab_focus()
        return False

    def _select_joined(self):
        """ the piece made by join, once it is in the list, is selected (as a click on it does). A cut found
        that comes back inside it is left out too: a split point removed can let one back that was too close
        to it to be used (Shortest piece). """
        st = self.st
        a, b = self.select_joined
        k = next((k for k, p in enumerate(self.pieces) if abs(p[0] - a) < 1e-3 and abs(p[1] - b) < 1e-3), None)
        if k is not None:
            self.select_joined = None
            self.selection.set_selected(k)  # (_piece_selected: its split point is selected, and shown)
            return
        back = [round(t, 3) for t, kind in st.cuts if kind == "auto" and a + 1e-3 < t < b - 1e-3
                and round(t, 3) not in st.off]
        if back:
            st.off.update(back)
            st._changed()

    def _piece_selected(self):
        if self.splicing or self.syncing:
            return
        self.select_joined = None
        piece = self._selected_piece()
        st = self.st
        self.graph.piece = piece
        if piece is not None:  # its split point is selected too (the first piece has none)
            i = next((i for i, (t, k) in enumerate(st.shown) if abs(t - piece[0]) < 1e-3), None)
            st.selected = st.cuts[i][0] if i is not None else None
            self.graph.selected = i
            self.ed.seek(piece[0])
        self.graph.queue_draw()
        self._refresh_frames()

    def _sync_list(self):
        """ the piece starting at the selected split point is selected in the list too """
        st = self.st
        i = st.index(st.selected)
        want = None
        if i is not None and i < len(st.shown):
            t = st.shown[i][0]
            want = next((n for n, p in enumerate(self.pieces) if abs(p[0] - t) < 1e-3), None)
        elif st.selected is None and self._selected_piece() is not None:
            return  # a piece picked in the list (the first, which starts at no split point)
        pos = Gtk.INVALID_LIST_POSITION if want is None else want
        if self.selection.get_selected() != pos:
            self.syncing = True
            try:
                self.selection.set_selected(pos)
                if want is not None and hasattr(self.piece_view, "scroll_to"):  # GTK 4.12
                    self.piece_view.scroll_to(want, Gtk.ListScrollFlags.NONE, None)
            finally:
                self.syncing = False
        self.graph.piece = self.pieces[want] if want is not None else None

    def _small_texture(self, t):
        """ the list picture of the frame at t, if there is one yet; otherwise it is asked for """
        k = round(t, 3)
        tex = self.small.get(k)
        if tex is not None:
            return tex
        a, clip = self.st.analysis, self.ed.clip
        data = a.data.pic(k) if a is not None and clip.orient == (0, False) else None  # (pictures of the cuts)
        if data is not None:
            return self.small.put(k, rgb_texture(*split_thumb_size(a.src), data))
        if k not in self.thumb_jobs:
            fetch = self.ed._preview_fetcher(72)

            def work(job):
                try:
                    tw, th, data = fetch(job, t)
                except UserError:
                    return
                idle(self._thumb_ready, k, tw, th, data)
            self.thumb_jobs[k] = self.app.light.submit(work, priority=6, name="split thumbnail")
        return None

    def _thumb_ready(self, k, tw, th, data):
        self.thumb_jobs.pop(k, None)
        if self.st.view is not self:
            return
        tex = self.small.put(k, rgb_texture(tw, th, data))
        for piece, box in self.bound.items():
            if round(piece[0], 3) == k:
                box.pic.set_paintable(tex)

    def piece_status(self, piece, text):
        box = self.bound.get(piece)
        if box is not None:
            box.status.set_text(text)

    # ----- what to make of the pieces

    def update_make(self):
        st = self.st
        n = len(st.kept())
        self.pieces_title.set_text("{} · {} kept".format(len(st.pieces), n))
        self.make_btn.set_label("Make {} Clip{}".format(n, "" if n == 1 else "s"))
        ok, why = st.can_make()
        self.make_btn.set_sensitive(ok)
        self.make_btn.set_tooltip_text(why or "Each piece kept becomes a clip in the list, in place of this one, "
                                       "with this clip's crop and settings")
        ok, why = st.can_make(files=True)
        self.export_btn.set_sensitive(ok)
        self.export_btn.set_tooltip_text(why or "Save each piece kept as a video of its own, made as Export Video "
                                         "would make it: with this clip's crop and settings, and the size, frame "
                                         "rate, quality and file type set for the video. Each is named after the "
                                         "video, with -part-0001, -part-0002… added.")
        self.make_note.set_text(st.save_note)
        self.make_note.set_visible(bool(st.save_note))

    def save_changed(self):
        st = self.st
        busy = st.save_job is not None
        for w in self.busy_widgets:
            w.set_sensitive(not busy)
        self.foot.set_visible_child_name("saving" if busy else "ready")
        self.save_bar.set_fraction(st.save_fraction)
        self.folder_btn.set_visible(not busy and bool(st.result_paths))
        if not busy:
            for piece, box in self.bound.items():
                box.status.set_text(st.status.get(piece, ""))
        self.update_make()


# ---------------------------------------------------------------- application

BaseApp = Adw.Application if Adw is not None else Gtk.Application


class App(BaseApp):
    def __init__(self, paths, notes, from_nautilus=False, split_only=False):
        super().__init__(application_id=APP_ID, flags=Gio.ApplicationFlags.NON_UNIQUE)
        self.paths, self.notes = paths, notes
        self.from_nautilus = from_nautilus  # then the app closes once the video is saved
        self.split_only = split_only  # opened to split: the first video given is shown in the Split tab
        self.caps = Caps()
        self.caps_known = threading.Event()
        self.light = JobQueue("light", max(2, min(8, (os.cpu_count() or 2))))
        self.heavy = JobQueue("heavy", 2)
        self.opencv = None  # downloading OpenCV (download_opencv): {'job', 'fraction', 'text', 'error'}
        self.window = None

    def do_startup(self):
        BaseApp.do_startup(self)
        global _gui_error_handler
        _gui_error_handler = ErrorCollector(self)
        provider = Gtk.CssProvider()
        load_css(provider, CSS)
        Gtk.StyleContext.add_provider_for_display(Gdk.Display.get_default(), provider,
                                                  Gtk.STYLE_PROVIDER_PRIORITY_APPLICATION)
        # the file dialogs don't add what is opened or saved to the desktop's list of recent files: nothing
        # of the videos is left behind once the app closes
        settings = Gtk.Settings.get_default()
        if settings is not None and settings.find_property("gtk-recent-files-enabled") is not None:
            settings.set_property("gtk-recent-files-enabled", False)
        # quit cleanly (stopping ffmpeg, removing temporary files) when asked to by a signal too
        for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
            GLib.unix_signal_add(GLib.PRIORITY_DEFAULT, sig, lambda: (self.quit(), False)[1])

    def do_activate(self):
        if self.window is not None:
            self.window.present()
            return
        self.window = MainWindow(self)
        self.window.present()
        for note in self.notes:
            self.window.add_banner("warning", note)
        if self.split_only:
            videos = [p for p in self.paths if os.path.splitext(p)[1].lower() not in IMAGE_EXTS]
            if videos:
                self.window.pending_split = os.path.abspath(videos[0])
            else:  # nothing given: ask which
                GLib.idle_add(lambda: (self.window.choose_split(), False)[1])
        self.window.add_paths(self.paths)
        self.light.submit(self._check_caps, priority=-1, name="caps")
        self.light.submit(lambda job: remove_stale_temporary_files(), priority=9, name="cleanup")

    def _check_caps(self, job):
        try:
            self.caps.check(job)
        finally:
            self.caps_known.set()
        if self.window is not None:
            idle(self.window.caps_ready)
        self.caps.check_tracker(job)  # (after: only following an object waits for it)
        log("ffmpeg:", self.caps.describe().replace("\n", "; "))
        if self.window is not None:
            idle(self.window.tracker_ready)

    def do_shutdown(self):
        kill_all_children()  # also stops anything new from starting
        remove_session_dir()
        if self.window is not None:
            for st in self.window.split_states.values():
                st.remove_partials()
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
        """ start the vid.stab analysis for a clip in the background, if it is needed; or for a clip that
        follows an object, the tracking of it """
        if not c.stab_on:
            return
        if self.caps.stab_method != "vidstab" and not c.following:
            c.stab_state = 'ready'
            c.emit(ClipEvent.STAB)
            return
        try:
            if c.following and not self.caps.can_follow:
                raise UserError(self.caps.follow_problem() if self.caps.tracker_checked
                                else "Not known yet whether objects can be tracked.")
            spec = analysis_spec(self.caps, c)
        except (UserError, Cancelled) as e:
            self.cancel_stab(c)  # (the work for what was asked before)
            c.stab_state, c.stab_error = 'error', str(e)
            c.emit(ClipEvent.STAB)
            return
        if os.path.exists(spec['trf']):
            c.stab_state, c.stab_progress = 'ready', 1.0
            c.emit(ClipEvent.STAB)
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
                c.emit(ClipEvent.STAB)

        def work(job):
            try:
                run_analysis(caps, spec, job, lambda f: idle(progress, f))
                idle(done, job, None)
            except UserError as e:
                idle(done, job, e)
            except OSError as e:  # (the RAM folder full, say)
                idle(done, job, UserError(str(e.strerror or e)))

        def done(job, err):
            if c.stab_job is not job:
                return
            c.stab_job = None
            if err:
                c.stab_state, c.stab_error = 'error', str(err)
                log("tracking the object failed" if spec['kind'] == 'track' else "stabilization analysis failed",
                    c.path, err, err.details or "")
            else:
                c.stab_state, c.stab_progress = 'ready', 1.0
            c.emit(ClipEvent.STAB)
        job_ref = [None]
        c.stab_job = job_ref[0] = self.heavy.submit(work, priority, name="track" if spec['kind'] == 'track'
                                                    else "vidstabdetect")
        c.stab_job.key = spec['key']
        c.emit(ClipEvent.STAB)

    @staticmethod
    def drop_proxy(c):
        if c.proxy and c.proxy.get('path'):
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

    def _request_live(self, c):
        """ the stabilized view with vid.stab: nothing is rendered. Each frame of the clip is drawn moved as
        vidstabtransform will move it (stab_path), worked out from the analysis, which saving needs anyway.
        c.proxy is then {'live': the moves, 'start': the time of their first frame, 'key'}; it is kept while
        the moves for changed settings are worked out, so the picture keeps its stabilization meanwhile. """
        try:
            if c.following and not self.caps.can_follow:
                raise UserError(self.caps.follow_problem())
            analysis = analysis_spec(self.caps, c)
        except (UserError, Cancelled) as e:
            c.proxy_state = 'error'
            log("no stabilized preview:", e)
            return
        if not os.path.exists(analysis['trf']):
            self.request_stab(c, priority=1)
            return  # the "stab" event brings us back here when the analysis is done
        st, w, h = dict(c.stab), c.width, c.height
        follow = analysis['kind'] == 'track'
        if follow:  # (the moves go by the crop and turn too)
            geo = follow_geometry(c)
            key = (analysis['key'], tuple(st[k] for k in FOLLOW_SETTINGS), tuple(sorted(geo.items())))
        else:
            key = (analysis['key'], st['smoothing'], st['zoom_mode'], st['zoom'], w, h)
        if c.proxy and c.proxy.get('key') == key:
            c.proxy_state = 'ready'
            return
        job = c.proxy_job
        if job is not None and not job.cancelled and getattr(job, "key", None) == key:
            return
        if job is not None:
            job.cancel()
        c.proxy_state, c.proxy_progress = 'rendering', 0.0
        caps = self.caps

        def work(job):
            try:
                if follow:
                    boxes = read_track(analysis['trf'])
                    moves = follow_path(boxes, st, geo)
                    idle(done, job, (moves, boxes), None)
                else:
                    moves = stab_path(stab_motions(caps, analysis['trf'], w, h, job), st, w, h)
                    idle(done, job, (moves, None), None)
            except UserError as e:
                idle(done, job, None, e)
            except OSError as e:  # (the RAM folder full, say)
                idle(done, job, None, UserError("Couldn't work out the stabilization: {}".format(e.strerror or e)))
            except Cancelled:
                raise  # (another one took its place)
            except Exception as e:  # reported, and the picture doesn't wait for it for ever
                report_exception(*sys.exc_info(), context="stab path")
                idle(done, job, None, UserError(str(e)))

        def done(job, got, err):
            if c.proxy_job is not job:
                return
            c.proxy_job = None
            if err:
                c.proxy_state = 'error'
                log("stabilized preview failed", c.path, err, err.details or "")
            else:  # (following an object, its track too: the editor draws its box)
                c.proxy = {'key': key, 'live': got[0], 'boxes': got[1], 'start': analysis['start']}
                c.proxy_state = 'ready'
            c.emit(ClipEvent.PROXY)
        c.proxy_job = self.light.submit(work, 0, name="stab path")
        c.proxy_job.key = key
        c.emit(ClipEvent.PROXY)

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

    # ----- the speech tools' work (transcribing, translating…), one request at a time for a clip

    def start_speech(self, c, req):
        """ do a speech request (run_speech_request) for the clip in the background; what it makes is added to
        its subtitles (or replaces the file it was made from) """
        if c.speech_job is not None or c.removed:
            return
        c.speech_state, c.speech_progress, c.speech_text, c.speech_error = 'working', 0.0, "Waiting…", None
        caps = self.caps
        others = tuple(c.subtitles)

        def progress(job, f, text):
            if c.speech_job is job:
                c.speech_progress = f
                if text:
                    c.speech_text = text
                c.emit(ClipEvent.SPEECH)

        def work(job):
            try:
                made = run_speech_request(job, c, caps, req, lambda f, text: idle(progress, job, f, text), others)
                idle(done, job, made, None)
            except UserError as e:
                idle(done, job, getattr(e, "made", None), e)  # (what was made before it failed is added)
            except OSError as e:
                idle(done, job, None, UserError(str(e.strerror or e)))

        def done(job, made, err):
            if c.speech_job is not job:
                return
            c.speech_job = None
            if err is not None:
                c.speech_state, c.speech_error = 'error', err
                log("the speech tools failed for", c.path, err, err.details or "")
            else:
                c.speech_state = 'off'
            if made and not c.removed:
                subs = list(c.subtitles)
                for entry, replaces in made:
                    at = next((i for i, sub in enumerate(subs) if sub[0] == replaces), None) if replaces else None
                    if at is not None:
                        subs[at] = entry
                    else:
                        path, lang, title, default = entry
                        subs.append((path, lang, title, default or not subs))  # (else the first a clip gets)
                # (one default at a time: a new file made the default, such as a translation, is the one)
                new_default = [e[0] for e, replaces in made if e[3] and replaces is None]
                if new_default:
                    subs = [sub[:3] + (sub[0] == new_default[-1],) for sub in subs]
                c.subtitles = tuple(subs)
                c.emit(ClipEvent.EDIT)
            c.emit(ClipEvent.SPEECH)
        c.speech_job = self.heavy.submit(work, 1, name="speech")
        c.emit(ClipEvent.SPEECH)

    def download_opencv(self):
        """ download OpenCV for Python into the tools' environment (setup_speech), to follow an object with
        when this Python has none; the panel shows how far it is (self.opencv), and is built again once it works """
        if self.opencv is not None and self.opencv['job'] is not None:
            return
        caps = self.caps

        def work(job):
            try:
                setup_speech(job, ["opencv"], progress=lambda f, text: idle(changed, job, f, text))
                caps.check_tracker(job)
                err = None if caps.tracker else UserError(caps.tracker_problem or "it doesn't work")
            except UserError as e:
                err = e
            except OSError as e:
                err = UserError(str(e.strerror or e))
            idle(done, job, err)

        def changed(job, f, text):
            if self.opencv is not None and self.opencv['job'] is job:
                self.opencv['fraction'] = max(0.0, min(1.0, f))
                if text:
                    self.opencv['text'] = text
                self._opencv_changed()

        def done(job, err):
            if self.opencv is None or self.opencv['job'] is not job:
                return
            self.opencv = None if err is None else {'job': None, 'fraction': 0.0, 'text': "", 'error': err}
            if err is not None:
                log("OpenCV wasn't downloaded:", err, err.details or "")
                self._opencv_changed()
            elif self.window is not None:
                self.window.tracker_ready()  # (the panels are built again, now able to follow)
        self.opencv = {'job': None, 'fraction': 0.0, 'text': "Getting OpenCV…", 'error': None}
        self.opencv['job'] = self.heavy.submit(work, 1, name="opencv")
        self._opencv_changed()

    def _opencv_changed(self):
        panel = self.window.panel if self.window is not None else None
        if panel is not None and getattr(panel, "opencv_btn", None) is not None and panel.clip.stab['mode'] == 'follow':
            panel._update_follow_status()

    def cancel_speech(self, c):
        if c.speech_job is not None:
            c.speech_job.cancel()
            c.speech_job = None
        c.speech_state = 'off'
        c.emit(ClipEvent.SPEECH)

    def request_proxy(self, c):
        """ make the stabilized preview of the clip (after the analysis, if needed): with vid.stab, how to move
        each frame (live_stab); with deshake, a small video of the kept part """
        if not c.stab_on or (self.caps.stab_method is None and not c.following):
            return
        if self.caps.stab_method == "vidstab" or c.following:
            self._request_live(c)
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
            c.emit(ClipEvent.PROXY)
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
                c.emit(ClipEvent.PROXY)

        def done(job, err):
            if c.proxy_job is not job:
                return
            c.proxy_job = None
            if err:
                c.proxy_state = 'error'
                log("stabilized preview failed", c.path, err, err.details or "")
            else:
                self._set_proxy(c, spec)
            c.emit(ClipEvent.PROXY)
        c.proxy_job = self.heavy.submit(work, 1, name="proxy")
        c.proxy_job.key = spec['key']
        c.emit(ClipEvent.PROXY)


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
