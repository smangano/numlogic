"""Read-only pilot statistics. Never serialize the underlying private records.

Charges are the existing meter's uncached-rate estimates, not provider bills.
Counts include reserved calls, even after an interruption. Token sums include
only reconciled usage. Outstanding holds leave the cache total unknown.
"""
from contextlib import closing
from pathlib import Path
from hashlib import sha256
import sqlite3

from . import examattempt, examcalibration, examdriver, exammeter


_MODES = {"pilot": "fake", "live-pilot": "live"}
# A finder can run successfully but fail to provide a proof. Evaluation
# replaces the 'frozen' event before the final attempt record is committed.
_EVALUATED = ("proved", "miss", "refuted", "inconclusive", "qualification", "qualification-missing")
_FINAL = _EVALUATED + ("context", "unproved", "rejected", "resource", "malformed", "incomplete")
_LIMIT = examcalibration.estimate(examcalibration.BUDGET["pilot"])


def _require(ok):
    if not ok:
        raise ValueError("inconsistent pilot journal")


def _slot(row):
    _require(type(row["pair"]) is int and row["arm"] in ("feedback", "retry"))
    return row["pair"], row["arm"]


def _cached(call):
    """Use the same receipt checks as the meter before sharing any cache count."""
    receipt = call["receipt"]
    _require(isinstance(receipt, dict))
    verified = exammeter._usage(receipt, call["countedInput"], call["maxOutput"])
    _require(all(call[k] == value for k, value in verified.items()))
    return receipt["usage"]["input_tokens_details"]["cached_tokens"]


def _usage(calls):
    known = [c for c in calls if not c["heldMicros"]]
    cache = [_cached(c) for c in known]
    usage = dict(calls=len(calls), unknownCalls=len(calls)-len(known),
                 cachedTokens=None if len(known) != len(calls) else sum(cache))
    for key in ("inputTokens", "outputTokens", "reasoningTokens", "chargedMicros", "heldMicros"):
        source = calls if key.endswith("Micros") else known
        _require(all(type(c[key]) is int and c[key] >= 0 for c in source))
        usage[key] = sum(c[key] for c in source)
    return usage


def _stage(attempts, calls, kind, limit):
    # Count a repair opportunity once per stage per attempt, even when
    # three successive rule revisions were tried before acceptance.
    turns = []
    for turn in range(1, limit+1):
        turns.append(dict(turn=turn,
                          calls=sum(c["kind"] == kind and c["turn"] == turn for c in calls),
                          successes=sum(a[kind+"Turn"] == turn for a in attempts)))
    return dict(turns=turns, repairAttempts=turns[1]["calls"],
                repairSuccesses=sum(t["successes"] for t in turns[1:]))


def _success(calls, kind, outcomes, limit):
    stage = [c for c in calls if c["kind"] == kind]
    _require(len(stage) <= limit)
    for i, c in enumerate(stage, 1):
        _require(type(c["turn"]) is int and c["turn"] == i)
        if c["outcome"] in outcomes:
            _require(i == len(stage) and not c["heldMicros"])
            return i
    return 0


def _report(path):
    with closing(sqlite3.connect(path.resolve().as_uri()+"?mode=ro", uri=True)) as db:
        [(digest, frozen)] = db.execute("SELECT digest, manifest FROM pilot_manifest")
    _require(type(frozen) is bytes and sha256(frozen).hexdigest() == digest)
    ledger = exammeter.inspect(path)
    mode = _MODES[ledger["scenario"]]
    status = ledger["status"]
    _require(status in ("completed", "halted", "running") and ledger["limitMicros"] == _LIMIT)
    calls = ledger["calls"]
    slots = {key: [] for key in examdriver._schedule("pilot")}
    for c in calls:
        _require(c["kind"] in ("rule", "finder"))
        slots[_slot(c)].append(c)
    finished = {}
    for row in examattempt.history(path):
        result = row["outcome"]
        key = _slot(result)
        _require(key in slots and key not in finished)
        finished[key] = result

    attempts = []
    for (pair, arm), events in slots.items():
        result = finished.get((pair, arm))
        if not events and result is None:
            continue
        rule = _success(events, "rule", ("accepted",), 4)
        finder = _success(events, "finder", ("frozen", *_EVALUATED), 2)
        usage = _usage(events)
        outcome, credit = "partial", False
        if result is not None:
            outcome, credit = result["status"], result["credit"]
            _require(outcome in _FINAL and credit is (outcome == "proved"))
            _require(result["calls"] == len(events) and not usage["unknownCalls"])
            _require(result["estimatedMicros"] == usage["chargedMicros"])
            _require((outcome in _EVALUATED) == bool(finder))
            if credit:
                _require(rule and events[-1]["outcome"] == "proved")
        attempts.append(dict(pair=pair, arm=arm, status=outcome, credit=credit,
                             ruleTurn=rule, finderTurn=finder, **usage))

    totals = _usage(calls)
    available = _LIMIT - totals["chargedMicros"] - totals["heldMicros"]
    _require(0 <= available == ledger["availableMicros"] and totals["unknownCalls"] <= 1)
    if status == "completed":
        _require(len(finished) == len(slots))
    return dict(version=1, manifestSHA256=digest, mode=mode, status=status,
                limitMicros=_LIMIT, availableMicros=available, totals=totals,
                rule=_stage(attempts, calls, "rule", 4), finder=_stage(attempts, calls, "finder", 2),
                proofs=sum(a["credit"] for a in attempts), attempts=attempts)


def build(path):
    """Export only aggregate counts, fixed labels and the public manifest digest."""
    try:
        return _report(Path(path))
    except (sqlite3.Error, OSError, LookupError, TypeError, ValueError, RecursionError, exammeter.Halt):
        # A malformed private row may include secrets in an exception message.
        raise ValueError("unreadable or inconsistent pilot journal") from None
