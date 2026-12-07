#!/usr/bin/env bash

set -eu

# Making the test videos takes a minute (one is 4K HEVC); do it now rather than on the first test run.
echo "Making the test media..."
bash tests/make_media.sh

echo
echo "Toolchain:"
echo "  $(python3 --version)"
echo "  PyGObject $(python3 -c 'import gi; print(gi.__version__)')"
echo "  GTK $(dpkg-query -W -f '${Version}' libgtk-4-1), libadwaita $(dpkg-query -W -f '${Version}' libadwaita-1-0)"
echo "  $(ffmpeg -version | head -1)"
echo
echo "Run the tests with:   tests/run.sh"
echo "Try the window in the desktop (port 6080):   ./combine.videos.new.py tests/media"
