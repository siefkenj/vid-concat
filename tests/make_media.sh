#!/bin/sh
# Make the test videos and pictures with ffmpeg's built-in sources, so the repo
# doesn't carry binary media. Each one exercises a case the script must handle.
#
#   tests/make_media.sh [folder]     (default: tests/media; skips files that exist)

set -eu

here=$(cd "$(dirname "$0")" && pwd)
out=${1:-$here/media}
mkdir -p "$out"
cd "$out"

ff() { ffmpeg -nostdin -hide_banner -loglevel error -y "$@"; }
make() {  # make NAME ARGS...: only when NAME is missing; written to a temporary name first
    name=$1; shift
    [ -e "$name" ] && return
    echo "  $name"
    ext=${name##*.}
    ff "$@" ".tmp-$$.$ext"
    mv ".tmp-$$.$ext" "$name"
}
tone() { echo "sine=frequency=$1:sample_rate=48000:duration=$2"; }

echo "Test media in $out:"
# plain 720p clip with sound
make a.mp4 -f lavfi -i "testsrc2=size=1280x720:rate=30:duration=5" -f lavfi -i "$(tone 440 5)" \
    -c:v libx264 -preset veryfast -pix_fmt yuv420p -c:a aac -shortest
# a name that would break an unquoted shell command or an ffmpeg filter argument
[ -e "it's [a]:b,c;d.mp4" ] || { echo "  it's [a]:b,c;d.mp4"; cp a.mp4 "it's [a]:b,c;d.mp4"; }
# 1080p at 29.97 fps, no audio stream
make b_noaudio.mov -f lavfi -i "testsrc=size=1920x1080:rate=30000/1001:duration=4.004" \
    -c:v libx264 -preset veryfast -pix_fmt yuv420p
# recorded sideways: 1280x720 frames with a 90° display rotation (a phone video)
if [ ! -e rot.mp4 ]; then
    echo "  rot.mp4"
    ff -f lavfi -i "testsrc2=size=1280x720:rate=30:duration=3" -f lavfi -i "$(tone 660 3)" \
        -c:v libx264 -preset veryfast -pix_fmt yuv420p -c:a aac -shortest ".rot-$$.mp4"
    # ffmpeg 6+ sets the display matrix this way; older ones use the "rotate" tag
    ff -display_rotation 90 -i ".rot-$$.mp4" -c copy rot.mp4 2>/dev/null ||
        ff -i ".rot-$$.mp4" -c copy -metadata:s:v:0 rotate=90 rot.mp4
    rm -f ".rot-$$.mp4"
fi
# a large still picture
make pic.jpg -f lavfi -i "testsrc2=size=4032x3024:rate=1" -frames:v 1 -q:v 3
# camera shake: a window wobbling over a larger picture, no audio
make shaky.mp4 -f lavfi -i "testsrc2=size=900x700:rate=30:duration=6" \
    -vf "crop=640:480:x='130+60*sin(t*11)+20*sin(t*37)':y='110+45*sin(t*13+1)+15*sin(t*29)'" \
    -c:v libx264 -preset veryfast -pix_fmt yuv420p
# an object to follow: an orange square with a blue middle, moving right along a wave over a grid, no audio.
# Its corner is at x = 40 + 120 t, y = 156 + 90 sin(1.5 t) (in the 640x360 frame), rounded down to an even pixel
make moving.mp4 -f lavfi -i "color=c=0x203040:size=640x360:rate=30:duration=4" \
    -f lavfi -i "color=c=0xff8000:size=48x48:rate=30,drawbox=x=12:y=12:w=24:h=24:color=0x1030c0:t=fill" \
    -filter_complex "[0:v]drawgrid=width=40:height=40:color=0x5a6a7a[bg];[bg][1:v]overlay=x='40+120*t':y='156+90*sin(1.5*t)':eval=frame:shortest=1,format=yuv420p" \
    -c:v libx264 -preset veryfast -pix_fmt yuv420p
# black bars top and bottom, for "Find black borders"
make letterbox.mp4 -f lavfi -i "testsrc2=size=1280x536:rate=25:duration=3" -f lavfi -i "$(tone 550 3)" \
    -vf "pad=1280:720:0:92:black" -c:v libx264 -preset veryfast -pix_fmt yuv420p -c:a aac -shortest
# non-square pixels (DVD-style 720x480 shown at 16:9)
make anamorphic.mkv -f lavfi -i "testsrc2=size=720x480:rate=25:duration=2" -vf "setsar=32/27" \
    -c:v libx264 -preset veryfast -pix_fmt yuv420p
# 4K HEVC
make uhd.mkv -f lavfi -i "testsrc2=size=3840x2160:rate=30:duration=2" -f lavfi -i "$(tone 330 2)" \
    -c:v libx265 -preset ultrafast -x265-params log-level=error:pools=none -pix_fmt yuv420p -c:a aac -shortest
# 20 s clip, for trimming and scrubbing
make long.mp4 -f lavfi -i "testsrc2=size=1280x720:rate=30:duration=20" -f lavfi -i "$(tone 440 20)" \
    -c:v libx264 -preset veryfast -pix_fmt yuv420p -c:a aac -shortest
# four scenes with hard cuts at 3 s, 5.5 s and 7.5 s, for splitting
make cuts.mp4 -f lavfi -i "testsrc2=size=640x360:rate=30:duration=3" -f lavfi -i "mandelbrot=size=640x360:rate=30" \
    -f lavfi -i "smptehdbars=size=640x360:rate=30:duration=2" \
    -f lavfi -i "life=size=640x360:rate=30:mold=10:ratio=0.5" -f lavfi -i "$(tone 440 10)" \
    -filter_complex "[0:v]format=yuv420p[a];[1:v]trim=duration=2.5,setpts=PTS-STARTPTS,format=yuv420p[b];[2:v]format=yuv420p[c];[3:v]trim=duration=2.5,setpts=PTS-STARTPTS,format=yuv420p[d];[a][b][c][d]concat=n=4:v=1:a=0[v]" \
    -map "[v]" -map 4:a -c:v libx264 -preset veryfast -g 250 -c:a aac -shortest
# (x265's pools=none: in a container its thread pools can't set their memory policy and say so for every
# frame, "set_mempolicy: Operation not permitted")
# HEVC with open GOPs (x265's default): frames stored after a keyframe are shown before it (test_frames)
make open_gop.mkv -f lavfi -i "testsrc2=size=640x360:rate=30:duration=4" \
    -c:v libx265 -preset ultrafast -x265-params "keyint=30:min-keyint=30:open-gop=1:log-level=error:pools=none" -pix_fmt yuv420p
# HDR: PQ (HDR10, with a mastering display and light level) and HLG, both 10-bit BT.2020 HEVC
hdr10="log-level=error:pools=none:master-display=G(13250,34500)B(7500,3000)R(34000,16000)WP(15635,16450)L(10000000,1):max-cll=1000,300"
make hdr_pq.mkv -f lavfi -i "testsrc2=size=640x360:rate=30:duration=2" -f lavfi -i "$(tone 500 2)" \
    -c:v libx265 -preset ultrafast -x265-params "$hdr10" -pix_fmt yuv420p10le \
    -color_primaries bt2020 -color_trc smpte2084 -colorspace bt2020nc -color_range tv -c:a aac -shortest
make hdr_hlg.mkv -f lavfi -i "testsrc2=size=640x360:rate=30:duration=2" \
    -c:v libx265 -preset ultrafast -x265-params log-level=error:pools=none -pix_fmt yuv420p10le \
    -color_primaries bt2020 -color_trc arib-std-b67 -colorspace bt2020nc -color_range tv
# a variable frame rate (as phones record): about 30 fps, the frames unevenly spaced, one missing at 1.5 s
# (every frame kept as timed: -fps_mode is ffmpeg 5.1's, -vsync before it)
if ffmpeg -hide_banner -h long 2>/dev/null | grep -q -- '^-fps_mode'; then sync="-fps_mode"; else sync="-vsync"; fi
make vfr.mp4 -f lavfi -i "testsrc2=size=320x240:rate=30:duration=3" \
    -vf "settb=1/1000,setpts='(N/30+0.01*mod(N,3)+gte(N,45)/30)/TB'" "$sync" passthrough -enc_time_base 1/1000 \
    -c:v libx264 -preset veryfast -pix_fmt yuv420p
# not a video: the start of an mp4 whose index (moov) is at the end
[ -e corrupt.mp4 ] || { echo "  corrupt.mp4"; head -c 200000 a.mp4 > corrupt.mp4; }
echo "done"
