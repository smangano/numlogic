"""D2.19. Replay independent cuts and keep conditional proof obligations open."""

import json

from . import d214apply, d216lean, d217lang, d217lean, d218
from . import d219deletions, d219goals, weighted_kernel

_NO_ANSWERS = object()


def submit(task, proposal, answers=_NO_ANSWERS):
    """Check a public proof. Later invocations must resupply the original inputs."""
    if answers is _NO_ANSWERS:
        answers = []
    if type(answers) is not list:
        raise ValueError("expected a list of answers")
    return _submit(task, proposal, answers)


def _submit(task, proposal, answers, *, control=None):
    if type(proposal) is not dict or proposal.get("kind") != "proof":
        raise ValueError("obligations requires a proof program")
    result = d218.submit(task, proposal)
    result.update(coverage=False, obligations=[], shortcut="none", deletions=[])
    if "audit" not in result:
        return result

    # The parent has already passed a disposable D2.18 worker. Derive all
    # goal identities from that exact packet, never from an old report.
    evidence = result["args"]
    leaves = d219goals.obligations(task, proposal, evidence)
    d219goals.match_answers(leaves, answers)
    with weighted_kernel._workspace() as (_, compile_module, replay):
        d217lean.prepare(task, evidence, proposal.get("using"), compile_module, replay, credit=True)
        if leaves:
            trace = d217lang.compile_proof(proposal, scanner=task["goal"] != "clock", credit=True)
            d217lean.replay_program(trace, compile_module, replay, supported=evidence is not None,
                                    conditional=True, credit=True)
        probe, complete = d219goals.check(task, proposal, leaves, answers, compile_module, replay)
        result.update(coverage=complete, obligations=leaves, shortcut=probe)
        result["deletions"] = d219deletions.replay_deletions(task, proposal, compile_module, replay)
        # Only the fixed public calibration invokes this separate diagnostic.
        # Neither the submission nor a child can import its conclusions.
        if control is not None:
            control(compile_module, replay)
    return result


def _genuine(compile_module, replay):
    proof = """import D217Proof
theorem counterexample : Proposal.u_good 9 ∧ Proposal.u_H 9 = 0 ∧
    ¬ (9 < 4 * 2 ^ Proposal.u_H 9) := by
  unfold Proposal.u_good
  decide +kernel
"""
    compile_module("D219Nine", proof.encode())
    replay(["D219Nine"])
    d214apply._audit(compile_module, "D219Nine", ["counterexample"])


def _changed(compile_module, replay):
    compile_module("D219Width", (d216lean._LEAN / "D219Width.lean").read_bytes())
    replay(["D219Width"])
    d214apply._audit(compile_module, "D219Width", ["D219.fits", "D219.phased", "D219.shortcut"])


def controls():
    from .d219controls import examples
    cases = []
    probes = {"idle": "none", "assume": "direct", "void": "contradiction"}
    for key, label, task, proposal, replies in examples():
        answers = []
        if replies:
            leaves = d219goals.obligations(task, proposal, None)
            if len(replies) != len(leaves):
                raise RuntimeError("missing control answer")
            answers = [dict(id=row["id"], proposal=p) for row, p in zip(leaves, replies)]
        result = _submit(task, proposal, answers, control={"phase": _genuine, "width": _changed}.get(key))
        if (result["status"] != ("proved" if key == "idle" else "partial")
                or result["shortcut"] != probes.get(key, "miss")
                or result["coverage"] != (key in ("idle", "half"))
                or any(c["status"] == "resource" for c in result["deletions"])):
            raise RuntimeError(f"unexpected {key} control result: {result['status']} {result['reason']}")
        cases.append(dict(id=key, label=label, task=task, proposal=proposal, answers=answers, result=result))
    return dict(format="oel.d219.obligations.v1", cases=cases,
                width_control=dict(counterexample=9, phased="proved", with_entry="proved"))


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
        raise ValueError("D2.19 report differs from fresh replay")
    return {c["id"]: dict(coverage=c["result"]["coverage"],
                          open=sum(o["status"] == "open" for o in c["result"]["obligations"]),
                          removable=[d["name"] for d in c["result"]["deletions"]
                                     if d["status"] == "survives"]) for c in report["cases"]}
