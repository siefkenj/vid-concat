""" shared by the Python tests: load the script as a module, and where things are """
import importlib.util
import os
import sys
from importlib.machinery import SourceFileLoader

TESTS = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(TESTS)
SCRIPT = os.path.join(ROOT, "vid-combine.py")
MEDIA = os.environ.get("VC_TEST_MEDIA", os.path.join(TESTS, "media"))
WORK = os.environ.get("VC_TEST_WORK", os.path.join(TESTS, ".work"))

os.environ["VIDCOMBINE_NO_DIALOGS"] = "1"  # report problems on the console, never in a blocking dialog
# the speech tools' folder (their settings, models, transcripts): a test's own, never ~/.config/vid-combine. The
# speech test's live part uses an installed one: VC_TEST_SPEECH=folder (see test_speech.py)
os.environ["VIDCOMBINE_AI_DIR"] = os.path.join(WORK, "speech-home")


def load():
    """ the script as a module (importing it loads GTK, so a display is needed: run under xvfb-run) """
    loader = SourceFileLoader("vc", SCRIPT)
    vc = importlib.util.module_from_spec(importlib.util.spec_from_loader("vc", loader))
    loader.exec_module(vc)
    return vc


def media(name):
    path = os.path.join(MEDIA, name)
    if not os.path.exists(path):
        sys.exit("missing test media {}: run tests/make_media.sh first".format(path))
    return path
