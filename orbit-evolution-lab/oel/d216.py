"""Offline D2.16 boundary. Tasks belong to the host. Proposals are inert data."""

from hashlib import sha256
import json
import os
from pathlib import Path
import signal
import subprocess
import sys

from . import d216gate, d216lean, d216plans


# Closed public calibration panel. No corpus scans or reference proof lookup.
PRACTICE = frozenset({7998, 315, 23649, 11502, 25902, 28350, 14247, 13814, 40338})
SUCCESSOR = 21566
_LIMIT_SECONDS = 120
_LAB = Path(__file__).resolve().parents[1]


def _encode(data):
    return json.dumps(data, ensure_ascii=True, allow_nan=False, sort_keys=True,
                      separators=(",", ":")).encode("ascii")


def _result(status, reason, trace=None, args=None):
    return dict(status=status, reason=reason, trace=trace or [], args=args)


def _check(task, proposal):
    # Validate before any solver or Lean process. Don't read the desired
    # statement, scanner rows, code, theorem name or imports from a proposal.
    d216lean.task_source(task)
    rows = task["rows"]
    code = d216lean.number(rows)
    if code not in PRACTICE and code != SUCCESSOR:
        return _result("unsupported", "Outside the public control panel.")
    if type(proposal) is not dict or type(proposal.get("kind")) is not str:
        return _result("rejected", "Expected one proposal kind.")
    kind = proposal["kind"]
    if kind not in ("price", "increase", "term"):
        return _result("unsupported", "Only bounded plans and proof terms are supported.")
    try:
        if kind == "term":
            if set(proposal) != {"kind", "term"}:
                raise ValueError("a direct proposal contains only kind and term")
            evidence = d216gate.validate(proposal["term"])
        else:
            d216plans.validate(proposal)
    except ValueError as exc:
        return _result("rejected", str(exc))

    trace, args = [], None
    if kind != "term":
        required = "cycles" if kind == "price" else "escape"
        if required != task["goal"]:
            return _result("unsupported", "The plan cannot establish this type of claim.")
        if kind == "price" and code not in PRACTICE:
            return _result("unsupported", "Pricing is disabled for this table.")
        result = d216plans.search(rows, proposal)
        trace = result["trace"]
        if result["status"] == "miss":
            if trace[0]["outcome"] == "state_limit":
                return _result("unsupported", "The reader exceeds eight reachable states.", trace)
            return _result("miss", "No candidate in this search.", trace)
        if result["status"] != "candidate" or result["kind"] != kind:
            raise RuntimeError("inconsistent solver response")
        args = evidence = result["args"]

    try:
        d216lean.verify(task, kind, evidence)
    except d216gate.ResourceLimit as exc:
        if kind != "term":
            raise
        return _result("resource", str(exc))
    except ValueError as exc:
        if kind != "term":
            # A solver's positive result failing its independent check is a
            # broken run. A bad direct proposal is an ordinary rejection.
            raise RuntimeError("solver candidate failed independent replay") from exc
        return _result("rejected", str(exc))
    return _result("proved", "Exact target passed Lean, replay and axiom checks.", trace, args)


def submit(task, proposal):
    """One proposal per disposable process. A timeout never counts as a miss."""
    return _submit(task, proposal, d216lean.task_source(task), extended=False)


def _submit(task, proposal, challenge, *, extended, credit=False):
    """The host selects a fixed worker. No packet controls the command."""
    data = _encode([task, proposal])
    if len(data) > 131072:
        raise ValueError("task and submission exceed 128 KiB")
    env = {k: os.environ[k] for k in ("PATH", "HOME", "ELAN_HOME", "TMPDIR") if k in os.environ}
    worker_module = "oel.d218" if credit else ("oel.d217" if extended else "oel.d216")
    with subprocess.Popen(
        [sys.executable, "-E", "-B", "-S", "-m", worker_module],
        cwd=_LAB, env=env,
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        start_new_session=True,
    ) as worker:
        try:
            out, err = worker.communicate(data, timeout=_LIMIT_SECONDS)
        except BaseException as exc:
            try:
                os.killpg(worker.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            worker.communicate()
            if not isinstance(exc, subprocess.TimeoutExpired):
                raise
            if not extended:
                raise RuntimeError("proposal exceeded its wall limit") from exc
            result = _result("resource", "Proposal exceeded its wall limit.")
        else:
            if worker.returncode or err:
                raise RuntimeError(f"gate process failed: {err.decode(errors='replace')[-1000:]}")
            result = json.loads(out)
    result["target_sha256"] = sha256(challenge.encode()).hexdigest()
    result["proposal_sha256"] = sha256(_encode(proposal)).hexdigest()
    return result


def controls():
    from .d216controls import examples, rows
    cases = []
    for key, label, code, goal, proposal, expected in examples():
        task = dict(rows=rows(code), goal=goal)
        result = submit(task, proposal)
        if result["status"] != expected:
            raise RuntimeError(f"unexpected control outcome for {key}: {result['status']}")
        cases.append(dict(id=key, code=code, label=label, task=task, proposal=proposal, result=result))
    return dict(format="oel.d216.gate.v1", cases=cases)


def run(*, write=None, check=None):
    if write is not None and check is not None:
        raise ValueError("choose either write or check")
    report = controls()
    data = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode()
    if write is not None:
        write.mkdir(parents=True, exist_ok=False)
        (write / "report.json").write_bytes(data)
    if check is not None:
        path = check / "report.json"
        if (set(check.iterdir()) != {path} or path.is_symlink() or not path.is_file()
                or path.read_bytes() != data):
            raise ValueError("D2.16 report differs from fresh replay")
    return {c["id"]: c["result"]["status"] for c in report["cases"]}


if __name__ == "__main__":
    # Private worker. Never used as an evaluator of scripts or shell strings.
    raw = sys.stdin.buffer.read(131073)
    if len(raw) > 131072:
        raise ValueError("oversize worker packet")
    task, proposal = json.loads(raw)
    sys.stdout.buffer.write(_encode(_check(task, proposal)))
