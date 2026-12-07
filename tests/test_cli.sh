#!/bin/sh
# The launcher and the options that need no window: --help, --version, --check, a bad option, and the
# errors shown when Python, PyGObject or ffmpeg is missing or broken. VIDCOMBINE_NO_DIALOGS keeps the
# error messages on the terminal, so nothing waits for a dialog to be closed.

set -u
here=$(cd "$(dirname "$0")" && pwd)
script="$here/../combine.videos.new.py"
work="${VC_TEST_WORK:-$here/.work}/cli"
rm -rf "$work" && mkdir -p "$work"
export VIDCOMBINE_NO_DIALOGS=1
failed=0

expect() {  # expect NAME EXIT-CODE TEXT-IN-OUTPUT COMMAND...
    name=$1 code=$2 text=$3; shift 3
    out=$("$@" 2>&1); got=$?
    if [ "$got" -ne "$code" ]; then
        echo "FAIL $name: exit code $got, expected $code"; echo "$out" | tail -5 | sed 's/^/    /'; failed=1
    elif [ -n "$text" ] && ! printf '%s' "$out" | grep -q -- "$text"; then
        echo "FAIL $name: no \"$text\" in the output"; echo "$out" | tail -5 | sed 's/^/    /'; failed=1
    else
        echo "ok   $name"
    fi
}

expect "--help" 0 "Usage:" "$script" --help
expect "--version" 0 "Combine Videos" "$script" --version
expect "--check" 0 "" "$script" --check
expect "unknown option" 2 "Unknown option" "$script" --bogus
# through /bin/sh explicitly, as Nautilus would run it
expect "run by sh" 0 "Combine Videos" sh "$script" --version

# no Python at all: the shell part says so
mkdir -p "$work/nopy"
expect "no python" 1 "Python 3 is not installed" env -i PATH="$work/nopy" HOME="$HOME" VIDCOMBINE_NO_DIALOGS=1 \
    /bin/sh "$script" --version
# Python without PyGObject (no site packages): explained, not a traceback
printf '#!/bin/sh\nexec %s -S "$@"\n' "$(command -v python3)" > "$work/py-nogi"
chmod +x "$work/py-nogi"
expect "no PyGObject" 1 "PyGObject" env VIDCOMBINE_PYTHON="$work/py-nogi" "$script" "$here/media/a.mp4"
# a broken ffmpeg: --check reports it and fails
mkdir -p "$work/badff"
printf '#!/bin/sh\necho "ffmpeg: error while loading shared libraries: libavcodec.so.60" >&2\nexit 127\n' \
    > "$work/badff/ffmpeg"
cp "$work/badff/ffmpeg" "$work/badff/ffprobe"
chmod +x "$work/badff/ffmpeg" "$work/badff/ffprobe"
expect "broken ffmpeg" 1 "" env PATH="$work/badff:$PATH" "$script" --check

rm -rf "$work"
[ "$failed" -eq 0 ] && echo "cli: OK"
exit "$failed"
