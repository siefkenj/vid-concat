#!/bin/sh
# Open the windows on the (virtual) display, let the background work run, then quit with SIGTERM the way
# a logout would. Fails on an exception in the log, a window that never appears, an app that doesn't
# exit, or a RAM folder or ffmpeg process left behind. Needs DISPLAY (xvfb-run) and xdotool.

set -u
here=$(cd "$(dirname "$0")" && pwd)
script="$here/../vid-combine.py"
media="${VC_TEST_MEDIA:-$here/media}"
work="${VC_TEST_WORK:-$here/.work}/gui"
rm -rf "$work" && mkdir -p "$work/cache"
export VIDCOMBINE_NO_DIALOGS=1 XDG_CACHE_HOME="$work/cache"
failed=0

ram_root() {
    for d in /dev/shm "${XDG_RUNTIME_DIR:-}" "/run/user/$(id -u)"; do
        [ -n "$d" ] && [ -d "$d" ] && [ -w "$d" ] && { echo "$d"; return; }
    done
}

smoke() {  # smoke NAME WINDOW-TITLE-REGEX ARGS...
    name=$1 title=$2; shift 2
    log="$work/$name.log"
    "$script" "$@" > "$log" 2>&1 &
    pid=$!
    shown=""
    i=0
    while [ $i -lt 100 ]; do  # up to 20 s for the window
        if xdotool search --onlyvisible --name "^$title\$" >/dev/null 2>&1; then shown=1; break; fi
        kill -0 $pid 2>/dev/null || break
        sleep 0.2; i=$((i + 1))
    done
    sleep 6  # probing, thumbnails, filmstrips, analysis
    kill -TERM $pid 2>/dev/null
    i=0
    while kill -0 $pid 2>/dev/null && [ $i -lt 50 ]; do sleep 0.2; i=$((i + 1)); done
    if kill -0 $pid 2>/dev/null; then
        echo "FAIL $name: still running 10 s after SIGTERM"; kill -KILL $pid; failed=1
    fi
    wait $pid 2>/dev/null
    problems=""
    [ -n "$shown" ] || problems="the \"$title\" window never appeared; "
    grep -q "EXCEPTION" "$log" && problems="${problems}an exception was logged; "
    root=$(ram_root)
    [ -n "$root" ] && ls -d "$root"/vid-combine-"$pid"-* >/dev/null 2>&1 &&
        problems="${problems}its RAM folder was left in $root; "
    pgrep -f "ffmpeg.*$media" >/dev/null && problems="${problems}an ffmpeg process was left running; "
    if [ -n "$problems" ]; then
        echo "FAIL $name: $problems"; sed 's/^/    /' "$log" | tail -40; failed=1
    else
        echo "ok   $name"
    fi
}

smoke "combine window" "Vid Combine \\([0-9.]+\\)" "$media/a.mp4" "$media/rot.mp4" "$media/pic.jpg" "$media/shaky.mp4" \
    "$media/corrupt.mp4" "$media/it's [a]:b,c;d.mp4"
smoke "folder" "Vid Combine \\([0-9.]+\\)" "$media"
smoke "split" "Vid Combine \\([0-9.]+\\)" --split "$media/cuts.mp4"

rm -rf "$work"
[ "$failed" -eq 0 ] && echo "gui: OK"
exit "$failed"
