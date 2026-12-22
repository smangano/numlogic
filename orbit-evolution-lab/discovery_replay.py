"""Offline M13 verification of a raw slot, independent of its published summary.

The schedule auditor supplies the request, including the expected incoming
library. Regenerate proposals and measurements before feeding them back. A
replay can check timing consistency but cannot reconstruct elapsed CPU time.
"""

import math
import random

from oel import driver, engine, fixed, weighted_kernel
from oel.generate import Search, canonical
from oel.interpreter import ResourceLimit
from oel.scanner import table
from oel.shapes import translate


_PHASES = ("generation_ms", "sample_ms", "production_ms", "checking_ms", "library_ms")


def _require(test, reason):
    if not test:
        raise ValueError(reason)


def _milliseconds(value):
    _require(type(value) in (int, float) and math.isfinite(value) and value >= 0,
             "invalid CPU time")
    return value


def _fixed(rows, choices, raw, late, proofs):
    choice = next(choices, None)
    _require(choice is not None, "attempt past end of fixed grid")
    kind, args = choice
    item = dict(kind=kind, args=args, checker="none")
    if late and "evidence" not in raw:
        return item
    outcome, item["evidence"] = fixed._produce(rows, kind, args)
    if outcome != "proof":
        fixed._check_miss(rows, item, outcome)
        item["verdict"] = outcome
        return item
    # A deadline may expire after generation or after checking. Recheck the
    # packet either way but never upgrade an unchecked attempt to a success.
    checker = fixed._fresh(rows, item) if proofs else ("lean" if kind == "weighted" else "finite")
    if not late or raw["checker"] != "none":
        item.update(checker=checker, verdict="verified")
    return item


def _typed(rows, probes, search, sampler, raw, late, proofs, counts):
    item = search.draw()
    item.update(checker="none", signature=[], survived=0)
    if late and "kind" not in raw:
        return item
    tree = item["tree"]
    candidate = translate(tree, rows)
    item["kind"] = candidate["method"] if candidate else "unsupported"
    try:
        witness = engine._sample(tree, rows, probes, item)
    except ResourceLimit as exc:
        item.update(verdict="resource", limit=exc.resource)
        return item
    if witness is not None:
        item["failed_seed"] = witness
    if candidate is None:
        if not late or "detail" in raw:
            item.update(verdict="unsupported", detail="No exact translation for this statement.")
        return item

    if witness is not None:
        # Independent arithmetic on the M11 statement for every local miss,
        # even if sampling itself consumed the last of the budget.
        packet = dict(format=driver.PACKET, candidate=candidate, kind="witness", body=witness)
        result = driver.check(candidate, packet)
        _require(result["verdict"] == "refuted", "sample disagrees with M11")
        if late and "probe_audit" not in raw and "packet" not in raw:
            return item
        if sampler is not None:
            item["probe_audit"] = sampler.select()
            if not item["probe_audit"]:
                counts["screened"] += 1
                item["verdict"] = "screened"
                return item
            counts["audited"] += 1
    else:
        if late and "packet" not in raw:
            return item
        packet = driver.produce(candidate)
        if packet["kind"] == "proof":
            result = engine.isolated(rows, tree, packet) if proofs else raw.get("result")
            if result is not None:
                _require(result["verdict"] == "verified", "positive proof failed replay")
        else:
            result = driver.check(candidate, packet)
            _require(result["verdict"] in ("refuted", "unsupported"), "invalid negative evidence")
    item["packet"] = packet
    if late and "result" not in raw and not item.get("probe_audit"):
        return item
    item.update(result=result, checker=result["checker"], verdict=result["verdict"])
    return item


def _check(request, result, proofs):
    rows = table(request["data"])
    method, limit = request["method"], request.get("work_limit")
    budget = 1000 * _milliseconds(request["seconds"])
    _require(0 < budget <= 3600000, "invalid slot budget")
    elapsed = _milliseconds(result["cpu_ms"])
    _require(abs(_milliseconds(result["overrun_ms"]) - max(0, elapsed - budget)) < 1e-6,
             "wrong overrun")
    expired = elapsed >= budget
    attempts = result["attempts"]
    counts = dict(attempts=len(attempts), screened=0, audited=0, in_time=0, late=0)
    library = request.get("library", [])
    carries = method in ("Directed", "Inherit")
    _require(carries or not library, "unexpected incoming library")
    if method == "Fixed":
        choices = fixed.schedule()
        _require("library" not in result, "fixed search exported a library")
    else:
        seed = request["seed"]
        search = Search(method, random.Random(seed), library)
        sampler = engine.ProbeAudit(seed, request["audit"]) if request.get("audit") is not None else None
        _require(limit is None or len(attempts) <= limit, "exceeded work limit")

    charged = 0
    for index, raw in enumerate(attempts, 1):
        last = index == len(attempts)
        late = raw["verdict"] == "timeout"
        _require(not late or (expired and last), "incorrect timeout")
        if method == "Fixed":
            item = _fixed(rows, choices, raw, late, proofs)
        else:
            item = _typed(rows, request["probes"], search, sampler, raw, late, proofs, counts)
        won = item.get("verdict") == "verified"
        if won:
            _require(last and late == expired, "wrong proof credit or continued after proof")
            counts["late" if late else "in_time"] += 1
        if late:
            item["verdict"] = "timeout"
        for phase in _PHASES:
            item[phase] = _milliseconds(raw[phase])
            charged += item[phase]
        if "packet" not in item and "evidence" not in item:
            _require(not item["production_ms"] and not item["checking_ms"], "charged missing evidence")
        if method == "Fixed":
            _require(not item["sample_ms"] and not item["library_ms"], "wrong fixed phases")
        elif "result" not in item:
            _require(not item["checking_ms"], "charged missing replay")
        # Exact JSON comparison also distinguishes bool from int in syntax,
        # signatures, ancestry, audit draws, and certificate parameters.
        _require(canonical(item) == canonical(raw), f"{method} attempt {index} differs on replay")
        if method != "Fixed":
            if not late:
                search.feedback(item)
            elif won and carries and item["library_ms"] and result["library"] != search.library:
                # The final elapsed-time read can revoke credit just after
                # an in-time feedback commit. No later proposals are allowed.
                search.feedback(dict(item, verdict="verified"))

    _require(charged <= elapsed + 1e-6, "phases exceed recorded slot CPU")
    if method != "Fixed":
        _require(canonical(result["library"]) == canonical(search.library if carries else []),
                 "exported library differs")
    if expired:
        expected = "timeout"
    elif counts["in_time"]:
        expected = "verified"
    elif method == "Fixed":
        _require(next(choices, None) is None, "fixed grid cut short")
        expected = "exhausted"
    else:
        _require(len(attempts) == limit, "search cut short")
        expected = "work_limit"
    _require(result["verdict"] == expected, "wrong slot credit")
    return counts


def check_slot(request, result, *, proofs=True):
    """Replay an engine.slot record. proofs=False only checks positive bookkeeping."""
    try:
        with weighted_kernel.worker([]):
            return _check(request, result, proofs)
    except (KeyError, IndexError, TypeError, OverflowError) as exc:
        raise ValueError("malformed discovery slot") from exc
