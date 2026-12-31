"""D2.18. Keep the exact verdict, solver comparison and proof-term audit separate."""

import json
import sys

from . import d216, d217, d217lean


def submit(task, proposal):
    """One fixed target. The attached plan gets its own full worker budget."""
    challenge = d217lean.target(task)
    result = d216._submit(task, proposal, challenge, extended=True, credit=True)
    if "audit" in result:
        audit = result["audit"]
        audit["plan"] = "none"
        if "using" in proposal:
            standalone = d217.submit(task, proposal["using"])
            audit["plan"] = standalone["status"]
            if standalone["status"] != "resource" and standalone["args"] != result["args"]:
                raise RuntimeError("plan-only replay produced different evidence")
    return result


def examples():
    from . import d217controls, d218phase
    from .d216controls import rows
    plan = dict(kind="sketch", reader=[1, 2, 3, None, 4, 4, None, None, 3, 2], gap=2, limit=6)
    task = dict(rows=rows(315), goal="cycles")
    yield "bridge", "315 · A proof with an attached plan", task, d217controls.bridge(plan), "proved"
    extra = d217controls.bridge(plan)
    extra["lemmas"].append(d217controls.lemma("discovery", [["x", "Nat"]], "x <= x+1", [["omega"]]))
    yield "unused", "315 · Add an unused lemma", task, extra, "proved"
    yield "clock", "Clock · A replaceable arithmetic step", {"goal": "clock"}, d217controls.clock(expose_step=True), "proved"
    yield ("phase", "40338 · Two open premises", dict(rows=rows(40338), goal="cycles"),
           d218phase.program(), "partial")


def run(*, write=None, check=None):
    if write and check:
        raise ValueError("choose either write or check")
    if write and write.exists():
        raise FileExistsError("choose a new file")
    cases = []
    for key, label, task, proposal, expected in examples():
        result = submit(task, proposal)
        if result["status"] != expected or "audit" not in result:
            raise RuntimeError(f"unexpected {key} result: {result['status']} {result['reason']}")
        cases.append(dict(id=key, label=label, task=task, proposal=proposal, result=result))
    report = dict(format="oel.d218.credit.v1", cases=cases)
    data = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode()
    if write:
        with write.open("xb") as stream:
            stream.write(data)
    if check and (check.is_symlink() or not check.is_file() or check.read_bytes() != data):
        raise ValueError("D2.18 report differs from fresh replay")
    return {c["id"]: c["result"]["status"] for c in cases}


if __name__ == "__main__":
    packet = sys.stdin.buffer.read(131073)
    if len(packet) > 131072:
        raise ValueError("oversize worker packet")
    task, proposal = json.loads(packet)
    sys.stdout.buffer.write(d216._encode(d217._check(task, proposal, credit=True)))
