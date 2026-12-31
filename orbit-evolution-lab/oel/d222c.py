"""Public D2.22c comparison and fresh kernel replay."""
from hashlib import sha256
import json
from . import d222csearch as search, d222tasks

CODES = (5022, 13814, 13820, 14247, 28935, 40338, 40554)
HERE = d222tasks.D2 / "d222c"


def tasks():
    return [dict(code=t["code"], family=t["family"], rows=t["rows"])
            for t in d222tasks.check()["tasks"] if t["code"] in CODES]


def generate():
    public = tasks()
    if tuple(t["code"] for t in public) != CODES:
        raise ValueError("public D2.22c task mismatch")
    return dict(cases=[dict(**t, **search.experiment(t["rows"])) for t in public])


PIN = "54f774d91776417197d8063c5c02525ad5ef34bdad78d3c9d0aac31ef0cbda82"


def encode(report):
    return json.dumps(report, separators=(",", ":"), sort_keys=True)+"\n"


def check():
    raw = (HERE / "report.json").read_bytes()
    if sha256(raw).hexdigest() != PIN or encode(generate()).encode() != raw:
        raise ValueError("D2.22c evidence disagrees with the frozen experiment")
    return json.loads(raw)


def summary(report):
    yield "Table   Learner 222     Learner 223     Direct          (depth / proposals)"
    for case in report["cases"]:
        cells = []
        for r in case["runs"]:
            mark = "limit " if r["status"] == "limit" else ""
            cells.append(f"{mark}{r['depth']} / {r['trials']}".ljust(16))
        yield (str(case["code"]).ljust(8)+"".join(cells)).rstrip()
        for r in case["runs"]:
            if r["seed"] and r["solution"]:
                removed = sum(w["x"] >= 0 for w in r["deletions"])
                yield (f"  Seed {r['seed']} selected {len(r['solution'])} tests. "
                       f"{removed} deletions refuted. Direct return at this depth: {r['return']}.")
