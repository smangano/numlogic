"""Offline D2.20 plans and local laws. A fit never awards target coverage."""

import json

from . import d217, d219


def submit(task, proposal, answers=d219._NO_ANSWERS):
    if type(proposal) is not dict:
        raise ValueError("expected a block or counter plan, or a proof using one")
    proof = proposal.get("kind") == "proof"
    plan = proposal.get("using") if proof else proposal
    if type(plan) is not dict or plan.get("kind") not in ("block", "counter"):
        raise ValueError("expected a block or counter plan, or a proof using one")
    if not proof:
        if answers is not d219._NO_ANSWERS:
            raise ValueError("only a proof can receive answers")
        result = d217.submit(task, proposal)
        result.update(coverage=False, obligations=[])
        return result
    result = d219.submit(task, proposal, answers)
    if "audit" in result:
        # Describe the supplied inductions. Counts are not a fitness measure.
        result["inductions"] = [d["name"] for d in result["trace"] if
                                any(line.lstrip().startswith("induction ") for line in d["lines"])]
    return result


def controls():
    from .d220controls import examples
    cases = []
    for key, label, task, proposal in examples():
        result = submit(task, proposal)
        expected = "miss" if key.startswith("no-") else "partial"
        if result["status"] != expected or result["coverage"]:
            raise RuntimeError(f"unexpected {key} control: {result['status']} {result['reason']}")
        if key == "proof":
            if (result["audit"]["plan"] != "partial"
                    or [(o["claim"], o["status"]) for o in result["obligations"]]
                    != [("wait", "open"), ("boundH", "open")]
                    or any(row["status"] == "resource" for row in result["deletions"])):
                raise RuntimeError("unexpected proof audit")
        cases.append(dict(id=key, label=label, task=task, proposal=proposal, result=result))
    return dict(format="oel.d220.search.v1", cases=cases)


def run(*, write=None, check=None):
    if write and check:
        raise ValueError("choose either write or check")
    if write and write.exists():
        raise FileExistsError("choose a new file")
    report = controls()
    data = (json.dumps(report, sort_keys=True, indent=2) + "\n").encode()
    if write:
        with write.open("xb") as stream:
            stream.write(data)
    if check and (check.is_symlink() or not check.is_file() or check.read_bytes() != data):
        raise ValueError("D2.20 report differs from fresh replay")
    return {c["id"]: dict(status=c["result"]["status"], coverage=c["result"]["coverage"],
                          open=sum(r["status"] == "open" for r in c["result"]["obligations"]))
            for c in report["cases"]}
