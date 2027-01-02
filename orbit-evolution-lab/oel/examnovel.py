"""Offline evaluation of four proposals. No model client or private journal."""
from concurrent.futures import ProcessPoolExecutor
from contextlib import ExitStack
from functools import cache
from multiprocessing import get_context
from itertools import repeat
from hashlib import sha256
import json
import shutil
import sys
from tempfile import TemporaryDirectory

from . import d222tasks, examiner as gate, examprobe, examprompts, examsearch as search
from .examsandbox import ExamError, Runner

HERE = gate.HERE / "new-rules"
IDS = ("R1", "R2", "R3", "R4")
MAIN = tuple(c for family in search.FAMILIES for c in family)
MEMORY = 13000
SECONDS = 400


def response(path):
    obj = gate.load(path)
    if not isinstance(obj, dict) or set(obj) != {"check", "proof", "obligations"}:
        raise ExamError("rejected", "expected check, proof, obligations")
    return obj


def draft(path):
    """Check only generic terms or synthetic input zero. Do not read the panel."""
    record = dict(file=path.name, sha256=sha256(path.read_bytes()).hexdigest())
    try:
        if "-finder-" in path.name:
            search.smoke(search.read_program(path))
            record.update(status="frozen")
        else:
            obj = gate.proposal(response(path))
            with gate.library() as bank, gate.admit(bank, obj) as (_, digest):
                record.update(status="accepted", digest=digest)
    except ExamError as err:
        if err.status == "unavailable":
            raise
        record.update(status=err.status, diagnostic=examprompts._diagnostics(str(err)))
    return record


def inspect(name):
    if name not in {f"{agent}-{kind}-{i}.txt" for agent in IDS
                    for kind, cap in (("rule", 4), ("finder", 2)) for i in range(1, cap+1)}:
        raise ValueError("invalid draft")
    print(json.dumps(draft(HERE / name), ensure_ascii=False), flush=True)


@cache
def panel():
    """Score six named public gaps. All other public tables are controls."""
    report = gate.load(gate.HERE / "report.json", 1 << 20)
    known = {r["code"] for rule in report["rules"] for r in rule["cases"]
             if r["status"] == "proved" and not r["synthetic"]}
    known.add(14247)  # the old stack construction also covers the block control
    codes = tuple(t["code"] for t in d222tasks.check()["tasks"])
    if len(codes) != 30 or len(known) != 24 or set(codes) != known.union(MAIN):
        raise ValueError("public portfolio or targets changed")
    return MAIN + tuple(c for c in codes if c in known)


def _bounded(session, case):
    """Same host theorem as examiner.apply, one case and the separate review limits."""
    code, rows = gate.evidence(case)
    text = f"""import ExamAudit
set_option maxRecDepth 60000
set_option maxHeartbeats 0
def data0 : List (List Int) := {rows}
theorem test0 : Submitted.check {code} data0 = true := by decide +kernel
theorem bounded0 : ∀ x : Nat, ∃ b : Nat, ∀ t : Nat, SmallMachineSlow.run {code} x t ≤ b :=
  fixed {code} data0 test0
#print axioms test0
#print axioms bounded0
"""
    with TemporaryDirectory(prefix="exam-alternative-") as tmp:
        runner = Runner(tmp, timeout=SECONDS, memory_mb=MEMORY)
        for path in session[0].glob("*.olean"):
            shutil.copyfile(path, runner.cwd / path.name)
        gate._audit(gate._build(runner, "Evidence", text), ["test0", "bounded0"])
        gate._replay(runner, ["Evidence"])


def evaluate(session, runner, source, code, sound):
    if code not in panel():
        raise ValueError("only the 30 public tasks")
    result = dict(code=code, stage="search", data=None)
    try:
        case = search.find(runner, source, code)
        result.update(stage="evidence" if sound else "diagnostic", data=case["data"])
        if sound:
            _bounded(session, case)
            result.update(status="proved")
        else:
            # A true Boolean without a theorem is only a lead.
            value = examprobe._evaluate(session[0], code, case["data"])
            result.update(status="check-"+value)
    except ExamError as err:
        if err.status not in ("miss", "resource", "rejected"):
            raise
        result.update(status=err.status, diagnostic=examprompts._diagnostics(str(err))[:500])
    return result


def _phases(agent, kind):
    return [turn for turn in agent["drafts"] if f"-{kind}-" in turn["file"]]


def check_frozen():
    manifest = gate.load(HERE / "frozen.json", 1 << 20)
    if [a["id"] for a in manifest] != list(IDS):
        raise ValueError("expected four proposers")
    for agent in manifest:
        if agent["drafts"] != _phases(agent, "rule") + _phases(agent, "finder"):
            raise ValueError("unexpected submission order")
        for kind, cap, success in (("rule", 4, "accepted"), ("finder", 2, "frozen")):
            drafts = _phases(agent, kind)
            if (not 1 <= len(drafts) <= cap or
                    any(t["status"] == success for t in drafts[:-1]) or
                    (len(drafts) < cap and drafts[-1]["status"] != success)):
                raise ValueError("invalid stopping point")
            for i, turn in enumerate(drafts, 1):
                name = f"{agent['id']}-{kind}-{i}.txt"
                if (turn["file"] != name or turn["status"] not in (success, "resource", "debt", "rejected")
                        or sha256((HERE/name).read_bytes()).hexdigest() != turn["sha256"]):
                    raise ValueError("draft drift")
    return manifest


def _batch(bank, agent):
    rule = _phases(agent, "rule")[-1]
    finder = _phases(agent, "finder")[-1]
    if finder["status"] != "frozen":
        return "unavailable-finder", None, None
    source = search.read_program(HERE / finder["file"])
    with ExitStack() as stack:
        try:
            obj = response(HERE / rule["file"])
            session = stack.enter_context(gate.admit(bank, obj) if rule["status"] == "accepted"
                                          else examprobe.candidate(bank, obj["check"]))
        except ExamError as err:
            if rule["status"] == "accepted" or err.status == "unavailable":
                raise
            return "unavailable-check", None, None
        sound = rule["status"] == "accepted"
        if sound and session[1] != rule["digest"]:
            raise ValueError("rule changed between qualification and replay")
        with search.engine() as runner:
            cases = []
            for code in panel():
                row = evaluate(session, runner, source, code, sound)
                print(agent["id"], code, row["stage"], row["status"], file=sys.stderr, flush=True)
                cases.append(row)
        return ("accepted" if sound else "diagnostic"), session[1], cases


def replay(parallel=False):
    agents = check_frozen()
    report = dict(version=1, main=MAIN, controls=panel()[len(MAIN):],
                  evidenceMiB=MEMORY, evidenceSeconds=SECONDS, spent=0, credit=False, agents=[])
    with gate.library() as bank, ExitStack() as stack:
        dispatch = map
        if parallel:
            # Native isolation requires one thread in each host process.
            pool = stack.enter_context(ProcessPoolExecutor(max_workers=len(IDS),
                                                           mp_context=get_context("spawn")))
            dispatch = pool.map
        batches = dispatch(_batch, repeat(bank, len(agents)), agents)
        for agent, (status, digest, cases) in zip(agents, batches, strict=True):
            if cases is None:
                cases = [dict(code=c, stage="unavailable", status="untested", data=None)
                         for c in panel()]
            report["agents"].append(dict(id=agent["id"], status=status, digest=digest,
                                         main=cases[:len(MAIN)], controls=cases[len(MAIN):]))
    return report


if __name__ == "__main__":
    if sys.argv[1:] in (["--run"], ["--run", "--parallel"]):
        print(json.dumps(replay("--parallel" in sys.argv), ensure_ascii=False, separators=(",", ":")))
    else:
        for filename in sys.argv[1:]:
            inspect(filename)
