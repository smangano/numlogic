"""Print or validate the public, pre-measurement M12 protocol hashes."""

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def hashes():
    def digest(*names):
        h = hashlib.sha256()
        for name in names:
            h.update(name.encode() + b"\0" + (ROOT / name).read_bytes() + b"\0")
        return h.hexdigest()
    files = ("initial.json", "productions.json", "LANGUAGE.md")
    return {"initial": digest(*files), "expanded": digest(*files, "revisit.json"),
            "calibration": digest("calibration.json")}


def verify():
    actual = hashes()
    if actual != json.loads((ROOT / "hashes.json").read_text()):
        raise ValueError("protocol differs from pre-measurement freeze")
    return actual


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
