# Vid Combine

Join video clips and pictures into one video, or split a video at its cuts, with a GTK 4 window
over ffmpeg. It runs from a terminal or from the Files (Nautilus) **Scripts** menu.

- **Combine:**
  - Reorder clips by dragging or with Alt+↑ / Alt+↓.
  - Trim each clip, crop it (with a magnifier at the edges), turn or mirror it, mute it, or
    stabilize it (vid.stab: **Stabilize Clip** in the clip's Stabilize tab, with its settings).
  - The video is saved as Matroska (`.mkv`), which holds any codec, sound and subtitles: a name
    ending in another video type (`.mp4`, `.webm`…) gets `.mkv` instead.
    Once the camera's motion has been analyzed, a stabilized clip is shown stabilized in every
    tab: its own frames moved as they will be saved, with nothing rendered, so changing the
    smoothing or zoom shows at once. The video is saved with those very moves, and with a crisp
    edge where the picture has moved away (vid.stab on its own blurs it). The Stabilize tab's
    **Preview** shows it **Original**, **Stabilized**, or **Side by Side**.
  - Follow an object (the Stabilize tab's **Follow Object**): drag a box around it on the
    picture (**Mark Object**, or M) and it is kept in the middle of the picture, or of the crop,
    as if the camera followed it. It is tracked with OpenCV from each mark on, and back to the
    start from the first one. Where the box slips off it (or where it was lost: red on the
    timeline), go to that frame and mark it again: only from there to the next mark is tracked
    again. The settings: how smoothly it follows, whether the picture holds still while the
    object stays near the middle, and the zoom (in as far as hiding the edges needs, or stay
    inside the picture and stop following at its edges, or show the edges). It is saved with the
    same moves the window shows, as a stabilized clip is.
  - Add subtitles (a clip's Subtitles tab, **Add Subtitles from File…**): SubRip (`.srt`) files timed from the start of the
    clip's video, in as many languages as you like. Each language (and name) becomes a SubRip
    subtitle track of the saved video, marked with its language, which viewers pick in their
    player. **Make default subtitles** marks the track players show until another is picked (the
    first file a clip gets is checked; one at a time; when clips mark different tracks, the first
    one is the default); with none checked, none is shown. The language is guessed from the
    file's name (`Film.en.srt`, `Film_French.srt`, `Film - English.srt`, `Film (fr).srt`) and can
    be changed, as can the track's name (to tell "English" from "English SDH"). Trimming the clip
    trims its subtitles; a clip with none in a language shows nothing in that track. The tab
    shows each file's line at the playhead, in a box of its own that scrolls when the line is
    long, and the clip's picture shows the default subtitles'
    line over it as mpv shows them (white, outlined in black, at the bottom of the kept part, in
    step with its height). In this tab the timeline marks where each file's lines are: a thin lane
    each along its bottom, in the colour of the swatch beside the file's name (the first four files),
    a bar for each line; over a lane, its name and line show. The magnifying glass shows a file's text, to read and search; **View
    Side by Side…** shows all of them at once, a column each: each of the default's lines has a
    row, with the other files' lines that overlap it beside it (so they scroll together, even when
    timed differently), and a double-click moves the playhead there. Export Separate Clips gives
    each piece its share. The Preview window has no subtitles.
  - **Subtitles from what is said** (the Subtitles tab's **Add Subtitles with AI…**), made on this
    computer:
    - Cohere's Transcribe 2 speech model (the full model, 4.3 GB, the default; or Nano, 0.9 GB,
      faster and less accurate) recognizes the speech in 14 languages, with each word's time, counted
      from the start of the video (where the sound starts later than the picture, that much later).
    - For the other languages (Russian, Ukrainian, Turkish, Hindi… about 100 in all), OpenAI's
      Whisper large-v3 turbo (1.6 GB) recognizes it: picking such a language picks Whisper (and
      if Transcribe 2 is picked anyway, Whisper is used, as the window says). It also tells
      which language is spoken among all of them. It leaves out most "uh"s and repeats on its
      own. Its words' times are moved off the pauses it would give them (the first word after one
      would otherwise start in it). Timing a script's words that weren't heard is done by Transcribe 2, when one is
      downloaded and the language is one of its 14.
      The words are laid out as subtitles: a pause, a new speaker or the end of a sentence starts
      the next; settings for characters a line, lines at once, and the longest and shortest time on
      screen. Keep everything said, or leave out "uh" and repeats.
    - With an NVIDIA card, the speech model runs on it when it has enough free video memory (the
      model, plus 2 GB to work in; Whisper, which hears 30 s at a time, 0.75 GB), else on the
      processor, and the tab says which under how far it is ("Using GPU (reserving 2.4 GB)", or
      "Using CPU (for GPU 2.4 GB is needed but only 2.1 GB is available)"); if the card runs out part way (another
      program took some), it starts again on the processor. The tools run in a process of their own,
      which ends with the app even when the app crashes or is killed, so none is left holding the
      card's memory.
    - **Speakers**: detected (Auto-detect speakers, each time; or say how many, or One speaker), each turn
      starting a new subtitle, with "Speaker 1:" if you like.
    - **Translate** (with the transcript; with **Add Translation…**, shown once the clip has subtitles,
      from any of its files, the default ones first; or from a file's ⋯ menu), into English unless
      they are in English (then the language picked last): Mozilla's
      Firefox Translations models, the ones Firefox translates pages with; between two languages
      neither of which is English, through English. Translated with the transcript, both are added
      and the translation is the default subtitles (if the translation fails, the transcript is
      still added). A transcript's translation is laid out as one; other subtitles keep their times.
    - **Word fixes**: words it gets wrong, as they should be (`Jon = John`, `Speaker 1 = Anna`),
      made in every transcript from then on, until the app closes.
    - A file's ⋯ menu: **Edit Text…** (the file as text, with find and replace; a file of your own
      is copied first, never changed), **Lay Out Lines…** (a transcript's or translation's lines
      again, with other settings), **Translate…**, **Time to the Speech…** (subtitles out of step,
      or made for another cut, moved to when their words are said; their text kept) and **Save
      As…** (a copy of one made here) or **Show in Folder** (a file of your own).
    - **Time a script to it**: a `.txt` of what is said (a subtitle a paragraph, or a line) timed
      to the speech, its words kept as written.
    - What is made is a subtitle file like any other: it follows the clip's trim and its place in
      the video. While the tools work, the tab shows how far they are, with Cancel.
    - What is made (transcripts, subtitles, edited copies) is kept in RAM with the other temporary
      files, and the choices made (language, layout, word fixes…) only in memory: all of it is gone
      once the app closes. Export the video, or use **Save As…**, to keep the subtitles.
    - The first use downloads what it needs, after saying how much: a Python environment with
      PyTorch and transformers (about 1.5 GB; 5 GB more with an NVIDIA card, for CUDA), the speech
      model, the speaker models (40 MB) and each language pair's translation model (about 40 MB).
      They are kept in `~/.config/vid-combine` (`$XDG_CONFIG_HOME/vid-combine`, or
      `$VIDCOMBINE_AI_DIR`): `python/` (the environment) and `models/`. Nothing of your videos is
      kept there (what earlier versions kept there, `subtitles/`, `transcripts/` and `speech.json`,
      is removed at start-up). Delete the folder to remove it all. It needs Python 3.11 or newer. The models have their makers' licences:
      Transcribe 2 Apache 2.0, Whisper MIT, the Firefox Translations models MPL 2.0, the speaker models (pyannote
      segmentation 3.0, 3D-Speaker CAM++) MIT and Apache 2.0.
  - Set a trim's start or end to the frame shown with **Use Current** (or I / O). While a
    trimmed clip plays, its time counts from the start of the trim; hover over it for the time
    in the whole video.
  - Each clip is encoded on its own, so a change re-encodes only that clip.
- **Codec** (below Size): H.264 (x264, the default: plays everywhere), H.265 / HEVC (x265:
  about half the size, slower), or a graphics card's encoder (NVIDIA NVENC, Intel Quick Sync,
  VA-API, AMD AMF, Apple VideoToolbox), which is much quicker but makes bigger files at the
  same quality. ffmpeg lists the hardware encoders it was built with whether or not the
  computer has the card, so opening the menu tries a short test encode with each: those that
  work can be chosen, the others say why not ("no NVIDIA driver"). The test is made once a
  session. Quality is x264's CRF; the other codecs use their closest setting. Kept HDR is
  encoded with x265. The preview is always x264.
  - **Don't re-encode** saves a single video as it is: as quick as copying it, nothing lost,
    in its own size and frame rate. Only when nothing needs encoding: one clip, not trimmed,
    cropped, turned, mirrored or stabilized (nor split into pieces), and HDR not made SDR. Its
    sound is kept as it is too, or muted, and subtitles can be added. When it can't be done,
    the note beside the menu says why, and Export offers H.264 instead.
- **Times or frames:** the Time / Frames switch in the title bar shows times in seconds or as
  frame numbers. Every time box takes either: `12.5`, `1:05.5`, `0:01:05:12` (a timecode) or
  `300f`, and `+10f` or `-2s` to move from where it is. In Frames, a plain whole number is a frame.
- **Split** (a clip's Split tab, between its Edit and Stabilize tabs):
  - Finds the scene cuts in the clip's kept part, starting when the tab is first opened, and
    proposes a split point at each; the search can be cancelled and carried on later. Split
    points can also be placed by hand (S).
  - Drag a split point, or move it a frame at a time with ← / →, while the three frames before it
    and the three from it on are shown. Clicking a piece in the Pieces list shows the split point
    it starts at, and ← / → there move that one too (Shift: 10 frames).
  - Each piece in the list has a ⤒ and a ⤓ button that join it with the piece before or after it
    (the split point between them is left out, or removed if it was placed by hand).
  - **Make N Clips** turns the pieces into clips in the list (each keeping the clip's crop and
    settings). **Export Separate Clips** saves each piece as a video of its own, made as Export
    Video would make it (the clip's crop and settings, and the window's size, frame rate, quality
    and codec), named after the video's file name with `-part-0001`, `-part-0002`… added.
  - It reads the video once from start to end and doesn't seek to every cut, so it suits videos
    many gigabytes long.
- **Nothing is left behind**: temporary files (including what the speech tools make, and their
  libraries' own temporary files and caches) live in RAM (`/dev/shm` or `$XDG_RUNTIME_DIR`), even
  after a crash and a restart; choices are only remembered until the app closes, and the file
  dialogs don't add your videos to the desktop's recent files. Only what you export, and the
  downloaded speech tools and models (which hold nothing of your videos), stay on disk.

## Requirements

- Python 3.8 or newer, with PyGObject
- GTK 4 (libadwaita is optional)
- ffmpeg
- to follow an object: OpenCV for Python (optional; its CSRT tracker, else KCF or MIL). It is
  loaded only in a process of its own that tracks the object, never in the window's. Without
  it, the Stabilize tab's **Download OpenCV** gets it once (about 90 MB, with pip, into the
  environment the speech tools use in `~/.config/vid-combine`; it needs Python 3.11 or newer):
  nothing to install yourself.
- for subtitles from speech: Python 3.11 or newer and an internet connection the first time (it
  installs the rest itself, apart from the system's Python: see above)

On Debian or Ubuntu:

```sh
sudo apt install ffmpeg python3-gi gir1.2-gtk-4.0 gir1.2-adw-1 \
    libgtk-4-media-gstreamer gstreamer1.0-plugins-good gstreamer1.0-libav \
    python3-opencv
```

Run `./vid-combine.py --check` to see what your ffmpeg (and OpenCV) supports.

## Use

```sh
./vid-combine.py [FILES or FOLDERS...]      # combine
./vid-combine.py --split VIDEO...           # split
```

To use it from Files, link it into the scripts folder. A link whose name contains "split" opens
the video in the Split tab:

```sh
ln -s "$PWD/vid-combine.py" ~/.local/share/nautilus/scripts/"Vid Combine"
ln -s "$PWD/vid-combine.py" ~/.local/share/nautilus/scripts/"Split video"
```

When started from Files, the app closes once the video is saved.

## Tests

```sh
tests/run.sh                # everything (about a minute)
tests/run.sh cli split      # some: cli, pipeline, follow, frames, times, split, subtitles, speech, codecs,
                            # editor, gui
tests/run.sh speech-live    # the speech tools themselves (downloads about 2.3 GB once, kept in tests/.work)
```

The tests make their own media with ffmpeg the first time (`tests/make_media.sh`, into
`tests/media/`). Windows open on a private virtual display (`xvfb-run`), so you need `xvfb` and
`xdotool` too.

- `test_cli.sh`: the launcher and the options that need no window, including the messages for a
  missing Python, PyGObject or ffmpeg.
- `test_pipeline.py`: combining end to end: crop, trim, turn and mirror, stabilization, pictures,
  no-audio and odd-named clips, non-square pixels, part reuse, and A/V sync.
- `test_follow.py`: following an object: the object lands in the middle of the crop however the
  clip is cropped, turned, mirrored or has non-square pixels, and each zoom mode keeps the crop
  inside the frame; it is tracked from its marks (forwards and backwards, and again only from a
  changed mark); and in the saved video it stays in the middle. The tracking part is skipped
  without OpenCV.
- `test_frames.py`: the editor's frames are exact: the frame times read from a video's packets are
  those of the frames ffmpeg decodes, and seeking to a frame gives that very picture, also with an
  uneven frame rate, a missing frame, or a file that starts after 0.
- `test_times.py`: what a time box reads from what is typed (seconds, m:s, timecode, frame numbers),
  in seconds and in frames, and stepping a frame at a time by the frames' real times.
- `test_split.py`: finding cuts, and splitting exactly and without re-encoding; the frame counts
  must come out exact.
- `test_subtitles.py`: reading `.srt` files (forgivingly, in UTF-8, UTF-16 with or without a byte
  order mark, or Windows-1252), guessing their language from their names, cutting them with a
  trim, lining several up side by side, one track per language over every clip, and the saved video's subtitle tracks: their
  times, languages, names and which is the default (also for an ffmpeg before 4.4).
- `test_speech.py`: subtitles from speech, without the speech tools: telling a text's language,
  laying words out as subtitles (line length, pauses, sentences, speakers' turns, Chinese and
  Japanese), word fixes, which model hears which language (Whisper for the ones Transcribe 2
  doesn't), timing a translation and a script by the words heard, choosing Firefox's
  translation model for a language pair, downloads (carried on where they stopped, checked against
  their hash) and running a translation model (a tiny made-up one, with numpy). With
  `VC_TEST_SPEECH` set to an installed speech folder (`tests/run.sh speech-live`): a recording of
  two people transcribed, its speakers told apart and translated, late subtitles put right, a
  script timed, and someone's subtitles translated; and transcribed by Whisper too, when its model
  is in that folder (it isn't downloaded for the test: 1.6 GB more).
- `test_codecs.py`: each codec's options, the hardware encoders' test encode (each works or
  says why not), x265 output, and Don't re-encode: a single video saved with its picture and
  sound bit for bit (muted, with subtitles, HDR), and refused for a trim, crop, turn, mirror,
  stabilization, pictures, several clips or split pieces. The saved name's `.mkv`. In the
  window: the Codec menu testing the hardware as it opens, choosing, exporting, and a copy
  leaving the clips' encoded parts for the next export.
- `test_editor.py`: drives the clip editor in the real window: playing with GStreamer, with ffmpeg's
  frames (alone, with GStreamer's sound, with GStreamer on trial, and instead of a GStreamer that
  never gets ready), pausing, seeking, a trim
  changed while playing, the stabilized view (drawn as vid.stab makes it), following an object
  (marking it, the picture keeping it in the middle, splitting the clip), the hover preview and
  the Split and Subtitles tabs (with the speech tools' windows and progress, the tools themselves standing
  in); stepping frame by frame (each frame shown at once, unevenly spaced ones exactly),
  a trimmed clip stopping on its last frame, and no flash of another frame as a clip's panel opens
  or is built again.
  Fails on a wrong playhead or play button, a stale picture, or an ffmpeg process left behind.
- `test_gui_smoke.sh`: opens the windows, then quits with SIGTERM. Fails on an exception, or on a
  RAM folder or ffmpeg process left behind.

CI (`.github/workflows/ci.yml`) runs:

- the tests in the development container (below), built from `.devcontainer/` as VS Code builds it;
- the tests on Ubuntu 22.04 (older GTK and ffmpeg), outside the container, as a check that doesn't block;
- a compile and launcher check on Python 3.8 and 3.13.

## Development container

`.devcontainer/` is the setup CI runs the tests in (Ubuntu 24.04), plus vim as the editor for git. In
VS Code, choose **Reopen in Container**. Nothing runs when it starts; `tests/run.sh` makes the
test media the first time.
