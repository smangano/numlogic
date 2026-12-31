"""Public reproduction of the D2.21 depth search, with no benchmark access."""

import json
from pathlib import Path
from . import d221search

ROOT = Path(__file__).resolve().parents[1]
PUBLIC = ROOT / "examples" / "d2"
REPORT = PUBLIC / "d221.json"


def inputs():
    data = PUBLIC / "d220-inputs"
    task, plan = (json.loads((data / name).read_text()) for name in ("task.json", "counter.json"))
    return task, plan


def generate():
    return d221search.search(*inputs())


def render(result):
    return json.dumps(result, indent=2, sort_keys=True) + "\n"


def check():
    result = generate()
    if REPORT.read_text() != render(result):
        raise ValueError("D2.21 report differs from the public search")
    return result
