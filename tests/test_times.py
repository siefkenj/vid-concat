""" the time boxes: what typed text gives (seconds, m:s, timecode, frame numbers, + and - amounts), as seconds
or, with the title bar's Frames switch on, a plain whole number as a frame number; and the TimeBox widget
taking it, showing it either way, and stepping a frame at a time, also where frames are unevenly spaced. Run
under a display (xvfb-run): loading the script loads GTK. """
import vctest

vc = vctest.load()
failures = []


def check(name, got, want):
    if isinstance(want, float) and isinstance(got, float) and abs(got - want) < 1e-9:
        got = want
    if got != want:
        failures.append(name)
        print("FAIL {}: got {!r}, want {!r}".format(name, got, want))


# ----- reading what was typed

read = vc.read_time_text
for text, frames, want in [
        ("12.5", False, ("", 12.5, "s")), ("12", False, ("", 12.0, "s")), ("12", True, ("", 12, "f")),
        ("12.0", True, ("", 12.0, "s")), ("12,5", True, ("", 12.5, "s")), (".5", True, ("", 0.5, "s")),
        ("12s", True, ("", 12.0, "s")), ("300f", False, ("", 300, "f")), ("f300", False, ("", 300, "f")),
        (" 300 F ", False, ("", 300, "f")), ("1:05.5", True, ("", 65.5, "s")), ("1:05", True, ("", 65.0, "s")),
        ("0:01:05.5", False, ("", 65.5, "s")), ("0:01:05:15", False, ("", 65.5, "s")),
        ("+10f", False, ("+", 10, "f")), ("-2", True, ("-", 2, "f")), ("-2", False, ("-", 2.0, "s")),
        ("", False, None), ("+", True, None), ("abc", False, None), ("1.5f", False, None), ("1:2:3:4:5", False, None),
        ("1:x", False, None), ("12.5.1", False, None), ("١٢", True, None)]:  # (Arabic digits: not taken)
    check("read {!r}{}".format(text, " (frames)" if frames else ""), read(text, 30, frames), want)

# ----- to a time: frame numbers are the start of that frame, other times snap to the nearest frame

table = vc.FrameTable([0.0, 0.04, 0.10, 0.12, 0.20, 0.25])  # unevenly spaced
tft = vc.time_from_text
check("frame by its table", tft("3", 30, True, table), 0.12)
check("frame past the last is the end", tft("6f", 30, False, table, end=0.3), 0.3)
check("frame without a table", tft("45", 30, True), 1.5)
check("seconds snap to the nearest frame", tft("0.11", 30, False, table), 0.10)
check("seconds snap without a table", tft("1.01", 30, False), 1.0)
check("frames on from the current one", tft("+2f", 30, False, table, current=0.04), 0.12)
check("seconds back from the current", tft("-0.5", 30, False, current=2.0), 1.5)
check("an amount needs a current value", tft("+2f", 30, False), None)
check("a length in frames", tft("15", 30, True, length=True), 0.5)
check("a length in seconds isn't snapped", tft("0.51", 30, True, length=True), 0.51)
check("not a time", tft("soon", 30, True), None)

check("shown in seconds", vc.time_text(1.5, 30), "1.50")
check("shown as a frame", vc.time_text(1.5, 30, True), "45")
check("shown as a frame of its table", vc.time_text(0.11, 30, True, table), "3")
check("a length shown in frames", vc.time_text(0.5, 30, True, length=True), "15")

# ----- the widget

changes = []
typing = []
box = vc.TimeBox(0, 10, 2.0, lambda: changes.append(box.get_value()), lambda: (30.0, None),
                 on_typing=lambda v, text: typing.append((v, text)))


def type_in(text):
    box.entry.set_text(text)
    box.entry.emit("activate")


vc.Units.frames = False
check("starts in seconds", box.entry.get_text(), "2.00")
type_in("90")
check("a plain number is seconds, kept in range", box.get_value(), 10.0)
type_in("90f")
check("a frame number in time mode", box.get_value(), 3.0)
check("shown back in seconds", box.entry.get_text(), "3.00")
check("told about each change", changes, [10.0, 3.0])
check("told what it read while typing", typing[-2], (3.0, "90f"))
check("told the typing is done", typing[-1], (None, None))

vc.Units.frames = True
box.refresh()
check("shown as a frame number", box.entry.get_text(), "90")
type_in("120")
check("a plain number is a frame in frame mode", box.get_value(), 4.0)
type_in("4.5")
check("a decimal point makes it seconds", box.get_value(), 4.5)
type_in("0:05")
check("a colon makes it a time", box.get_value(), 5.0)
type_in("soon")
check("what it can't read leaves the value", box.get_value(), 5.0)
check("and is marked", box.entry.has_css_class("error"), True)
box.commit(leaving=True)
check("leaving puts the value back", (box.entry.get_text(), box.entry.has_css_class("error")), ("150", False))
box.step(1)
check("+ moves a frame", box.entry.get_text(), "151")
box.step(-10)
check("- moves frames back", box.entry.get_text(), "141")

uneven = vc.TimeBox(0, 0.3, 0.0, None, lambda: (30.0, table))
uneven.step(1)
uneven.step(1)
check("steps go by the frames' times", uneven.get_value(), 0.10)
uneven.step(10)
check("stepping past the last frame stops at the end", uneven.get_value(), 0.3)

length = vc.TimeBox(0.1, 600, 0.5, None, lambda: (30.0, None), length=True, step=0.5, digits=1)
check("a length in frames", length.entry.get_text(), "15")
vc.Units.frames = False
length.refresh()
check("a length in seconds", length.entry.get_text(), "0.5")
length.step(1)
check("a length in seconds steps by its step", length.get_value(), 1.0)

if failures:
    raise SystemExit("{} failed".format(len(failures)))
print("ok   time boxes")
