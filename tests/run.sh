#!/bin/sh
# Run every test. Makes the test media first if needed. The window tests need a display: this re-runs
# itself on a private virtual one (xvfb-run), so test windows never land on your desktop. Set
# VC_TEST_DISPLAY=1 to use the current display instead (to watch them).
#
#   tests/run.sh              all tests
#   tests/run.sh cli split    only these (cli, pipeline, split, gui)

set -u
here=$(cd "$(dirname "$0")" && pwd)

if [ -z "${VC_TEST_XVFB:-}" ] && [ -z "${VC_TEST_DISPLAY:-}" ] && command -v xvfb-run >/dev/null 2>&1; then
    export VC_TEST_XVFB=1
    exec xvfb-run -a -s "-screen 0 1600x1000x24" "$0" "$@"
fi
if [ -z "${DISPLAY:-}" ] && [ -z "${WAYLAND_DISPLAY:-}" ]; then
    echo "No display and no xvfb-run: install xvfb (apt install xvfb)." >&2
    exit 1
fi

"$here/make_media.sh" || exit 1
tests=${*:-cli pipeline split gui}
failed=""
for t in $tests; do
    echo
    echo "=== $t"
    case $t in
        cli) sh "$here/test_cli.sh" ;;
        pipeline) python3 "$here/test_pipeline.py" ;;
        split) python3 "$here/test_split.py" ;;
        gui) sh "$here/test_gui_smoke.sh" ;;
        *) echo "unknown test: $t"; false ;;
    esac || failed="$failed $t"
done
echo
if [ -n "$failed" ]; then
    echo "FAILED:$failed"
    exit 1
fi
echo "All tests passed."
