"""Offline proof programs and reader sketches, on public tasks only."""

from hashlib import sha256
import json
import sys

from . import d216, d216gate, d216lean, d217lang, d217lean, d217sketch
from .d216 import _result


def _fit(task, plan):
    """Only a checked positive answer will receive credit from the caller."""
    if task["goal"] != "cycles" or d216lean.number(task["rows"]) not in d216.PRACTICE:
        return _result("unsupported", "This search requires a practice repetition task.")
    from . import d217lock, d217window, d220search
    kind = plan["kind"]
    method = {"sketch": d217sketch, "window": d217window, "lock": d217lock,
              "block": d220search, "counter": d220search}[kind]
    try:
        method.validate(plan)
    except ValueError as exc:
        return _result("rejected", str(exc))
    try:
        result = method.search(task["rows"], plan)
    except d216gate.ResourceLimit as exc:
        return _result("resource", str(exc))
    if result["status"] == "miss":
        if kind in ("block", "counter"):
            why = ("No such index among the fits." if result["trace"][0]["fits"]
                   else "No fit under these local certificate conditions.")
        elif kind == "window":
            why = "The recorded input exceeds this width window."
        elif kind == "lock":
            why = "No independent low prefix with this width and first return."
        else:
            why = ("Completion budget spent. Untried fillings remain."
                   if result["trace"][0]["outcome"] == "limit"
                   else "No fit among all fillings within the price bounds.")
        return _result("miss", why, result["trace"])
    if result["status"] != "candidate" or result["args"] is None:
        raise RuntimeError("inconsistent search response")
    keys = {"lock": ("width", "period"), "block": ("width",), "counter": ("width",)}
    for key in keys.get(kind, ("gap",)):
        if result["args"][key] != plan[key]:
            raise RuntimeError("evidence belongs to another search")
    return result


def _check(task, proposal, *, credit=False):
    d217lean.target(task)
    scanner = task["goal"] != "clock"
    if scanner and d216lean.number(task["rows"]) not in d216.PRACTICE | {d216.SUCCESSOR}:
        return _result("unsupported", "Outside the public control panel.")
    if type(proposal) is not dict or type(proposal.get("kind")) is not str:
        return _result("rejected", "Expected one proposal kind.")
    kind = proposal["kind"]
    if kind in ("sketch", "window", "lock", "block", "counter"):
        from . import d217lock, d217window
        fit = _fit(task, proposal)
        if fit["status"] != "candidate":
            return fit
        try:
            if kind in ("block", "counter"):
                from . import d220lean
                d220lean.verify(task, proposal, fit["args"])
                return _result("partial", "Lean verified local laws. This plan does not prove repetition.",
                               fit["trace"], fit["args"])
            if kind == "lock":
                d217lock.verify(task, fit["args"])
                return _result("partial", "Lean verified a low-prefix return. The upper bits remain open.",
                               fit["trace"], fit["args"])
            if kind == "window":
                d217window.verify(task, fit["args"])
                return _result("proved", "Window bound passed the exact repetition check.",
                               fit["trace"], fit["args"])
            d216lean.verify(task, "price", fit["args"])
        except ValueError as exc:
            raise RuntimeError("candidate failed independent replay") from exc
        return _result("proved", "Completed reader passed the exact repetition check.",
                       fit["trace"], fit["args"])
    if kind != "proof":
        if scanner and kind in ("term", "price", "increase"):
            return d216._check(task, proposal)
        return _result("unsupported", "Unsupported proposal for this task.")

    try:
        trace = d217lang.compile_proof(proposal, scanner=scanner, credit=credit)
    except ValueError as exc:
        return _result("rejected", str(exc))
    args = None
    if "using" in proposal:
        fit = _fit(task, proposal["using"])
        if fit["status"] != "candidate":
            return fit
        args = fit["args"]
    try:
        audit = d217lean.verify(task, proposal, args, credit=credit)
    except d216gate.ResourceLimit as exc:
        return _result("resource", str(exc), trace, args)
    except ValueError as exc:
        return _result("rejected", str(exc), trace, args)
    if "assuming" in proposal:
        result = _result("partial", "Conditional proof only. The stated premise remains open.", trace, args)
    else:
        result = _result("proved", "All declarations and the requested theorem passed Lean replay and audit.",
                         trace, args)
    if credit:
        result["audit"] = audit
    return result


def submit(task, proposal):
    # Only an explicitly unlabelled table permits a choice. The host still
    # constructs ONE of the two fixed types before admitting any evidence.
    if type(task) is dict and set(task) == {"rows"}:
        if type(proposal) is not dict or set(proposal) != {"side", "submission"}:
            raise ValueError("an unlabelled table requires side and submission")
        if len(d216._encode([task, proposal])) > 131072:
            raise ValueError("task and submission exceed 128 KiB")
        task = dict(task, goal=proposal["side"])
        result = submit(task, proposal["submission"])
        result["proposal_sha256"] = sha256(d216._encode(proposal)).hexdigest()
        result["side"] = task["goal"]
        return result
    return d216._submit(task, proposal, d217lean.target(task), extended=True)


def controls(*, local=False):
    from .d217controls import examples, local_examples
    cases = []
    for key, label, task, proposal, expected in (local_examples if local else examples)():
        result = submit(task, proposal)
        if result["status"] != expected:
            raise RuntimeError(f"unexpected {key} result: {result['status']} {result['reason']}")
        # Publish the first diagnostic line. A live submission also gets the
        # proof context. Lean's ordering of local variables can vary by host.
        result["reason"] = result["reason"].splitlines()[0]
        cases.append(dict(id=key, label=label, task=task, proposal=proposal, result=result))
    return dict(format="oel.d217.local.v1" if local else "oel.d217.proofs.v1", cases=cases)


def run(*, write=None, check=None, local=False):
    if write is not None and check is not None:
        raise ValueError("choose either write or check")
    if write is not None and write.exists():
        raise FileExistsError("choose a new directory for D2.17")
    report = controls(local=local)
    data = (json.dumps(report, sort_keys=True, indent=2) + "\n").encode()
    if write is not None:
        if local:
            with write.open("xb") as stream:
                stream.write(data)
        else:
            write.mkdir(parents=True, exist_ok=False)
            (write / "report.json").write_bytes(data)
    if check is not None:
        path = check if local else check / "report.json"
        if ((not local and set(check.iterdir()) != {path}) or path.is_symlink() or not path.is_file()
                or path.read_bytes() != data):
            raise ValueError("D2.17 report differs from fresh replay")
    return {c["id"]: c["result"]["status"] for c in report["cases"]}


if __name__ == "__main__":
    raw = sys.stdin.buffer.read(131073)
    if len(raw) > 131072:
        raise ValueError("oversize worker packet")
    task, proposal = json.loads(raw)
    sys.stdout.buffer.write(d216._encode(_check(task, proposal)))
