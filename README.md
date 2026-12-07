# Combine Videos

Join video clips and pictures into one video, or split a video at its cuts, with a GTK 4 window
over ffmpeg. It runs from a terminal or from the Files (Nautilus) **Scripts** menu.

- **Combine:**
  - Reorder clips by dragging or with Alt+↑ / Alt+↓.
  - Trim each clip, crop it (with a magnifier at the edges), turn or mirror it, mute it, or
    stabilize it (vid.stab, like OpenShot).
  - Preview the result.
  - Each clip is encoded on its own, so a change re-encodes only that clip.
- **Split:**
  - Finds the cuts in a video and proposes where to split it.
  - Saves the pieces either exactly at the cut frame (re-encoded), or fast without re-encoding
    (each cut moves to the next keyframe where a copied piece plays cleanly).
  - It reads the video once from start to end and doesn't seek to every cut, so it suits videos
    many gigabytes long.
- **Temporary files** live in RAM (`/dev/shm` or `$XDG_RUNTIME_DIR`), so nothing is left behind,
  even after a crash and a restart.

## Requirements

- Python 3.8 or newer, with PyGObject
- GTK 4 (libadwaita is optional)
- ffmpeg

On Debian or Ubuntu:

```sh
sudo apt install ffmpeg python3-gi gir1.2-gtk-4.0 gir1.2-adw-1 \
    libgtk-4-media-gstreamer gstreamer1.0-plugins-good gstreamer1.0-libav
```

Run `./vid-combine.py --check` to see what your ffmpeg supports.

## Use

```sh
./vid-combine.py [FILES or FOLDERS...]      # combine
./vid-combine.py --split VIDEO...           # split
```

To use it from Files, link it into the scripts folder. A link whose name contains "split" opens
the split window instead:

```sh
ln -s "$PWD/vid-combine.py" ~/.local/share/nautilus/scripts/"Combine videos"
ln -s "$PWD/vid-combine.py" ~/.local/share/nautilus/scripts/"Split video"
```

When started from Files, the app closes once the video is saved.

## Tests

```sh
tests/run.sh                # everything (about a minute)
tests/run.sh cli split      # some: cli, pipeline, split, gui
```

The tests make their own media with ffmpeg the first time (`tests/make_media.sh`, into
`tests/media/`). Windows open on a private virtual display (`xvfb-run`), so you need `xvfb` and
`xdotool` too.

- `test_cli.sh`: the launcher and the options that need no window, including the messages for a
  missing Python, PyGObject or ffmpeg.
- `test_pipeline.py`: combining end to end: crop, trim, turn and mirror, stabilization, pictures,
  no-audio and odd-named clips, non-square pixels, part reuse, and A/V sync.
- `test_split.py`: finding cuts, and splitting exactly and without re-encoding; the frame counts
  must come out exact.
- `test_gui_smoke.sh`: opens the windows, then quits with SIGTERM. Fails on an exception, or on a
  RAM folder or ffmpeg process left behind.

CI (`.github/workflows/ci.yml`) runs:

- the tests on Ubuntu 24.04;
- the tests on Ubuntu 22.04 (older GTK and ffmpeg), as a check that doesn't block;
- a compile and launcher check on Python 3.8 and 3.13.

## Development container

`.devcontainer/` has the same Ubuntu 24.04 setup as CI, plus vim as the editor for git. In
VS Code, choose **Reopen in Container**. Nothing runs when it starts; `tests/run.sh` makes the
test media the first time. To try the window by hand, open the desktop on forwarded port 6080
(password `vscode`), then run `./vid-combine.py tests/media` in a terminal.
