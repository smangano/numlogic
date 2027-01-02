"""Offline rehearsal of bounded Lean repairs and a single finder submission.

Usage is supplied by the caller, never inferred from source length. The
journal is local research data. It confers no authority to spend or prove.
"""
from contextlib import ExitStack, closing
from hashlib import sha256
import json
import sqlite3

from . import examcalibration as cal, examiner as gate, examprobe, examsearch
from .examsandbox import ExamError


def _encode(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False,
                      allow_nan=False).encode("utf-8")


def _usage(row, field, limit):
    if type(row[field]) is not int or not 1 <= row[field] <= limit:
        raise ValueError(f"{field} must be between 1 and {limit}")
    return row[field]


def validate(spec, search):
    """Validate the *whole* offline ledger before spending any local resources."""
    b = cal.BUDGET
    fields = {"pair", "arm", "turns"} | ({"finder"} if search else set())
    if (type(spec) is not dict or set(spec) != fields or type(spec["pair"]) is not int
            or not 1 <= spec["pair"] <= b["full"] or spec["arm"] not in ("retry", "feedback")):
        raise ValueError("expected pair 1..32, arm, turns and finder usage only with --search")
    turns = spec["turns"]
    if type(turns) is not list or not 1 <= len(turns) <= b["ruleTurns"]:
        raise ValueError("expected one to four compilation turns")
    source_fields = {"inputTokens", "outputTokens"}
    left = b["ruleOutput"]
    for i, turn in enumerate(turns):
        if type(turn) is not dict or set(turn) != source_fields | {"rule"}:
            raise ValueError("expected rule, inputTokens, outputTokens")
        _usage(turn, "inputTokens", b["ruleInput"])
        left -= _usage(turn, "outputTokens", left if i else b["ruleFirstOutput"])
        if len(_encode(turn["rule"])) > 65536:
            raise ValueError("rule exceeds 64 KiB")
    if search:
        finder = spec["finder"]
        if type(finder) is not dict or set(finder) != source_fields:
            raise ValueError("expected finder inputTokens and outputTokens")
        _usage(finder, "inputTokens", b["searchInput"])
        _usage(finder, "outputTokens", b["searchFirstOutput"])


def _ledger(spec):
    rows = spec["turns"]
    used = sum(r["outputTokens"] for r in rows)
    # A manual --attempt attaches one final program. Metered journals
    # also charge every unsuccessful finder draft before that freeze.
    calls = [*rows, spec["finder"]] if "finder" in spec else rows + spec.get("finderTurns", [])
    # A cut-off response costs tokens but is never a draft or a repair.
    if "cutoff" in spec:
        calls = [*calls, spec["cutoff"]]
        if spec["cutoff"]["kind"] == "rule":
            used += spec["cutoff"]["outputTokens"]
    total = sum(r["inputTokens"] * cal.BUDGET["inputRate"] +
                r["outputTokens"] * cal.BUDGET["outputRate"] for r in calls)
    return dict(pair=spec["pair"], arm=spec["arm"], turns=[], credit=False, cases=[],
                remainingOutput=cal.BUDGET["ruleOutput"]-used, calls=len(calls),
                estimatedMicros=total, spent=0)


def _compile(bank, spec, stack):
    result = _ledger(spec)
    session = None
    for turn in spec["turns"]:
        if session is not None:
            raise ValueError("a rule was already accepted, no further compilation turns")
        row = dict(inputTokens=turn["inputTokens"], outputTokens=turn["outputTokens"],
                   sourceDigest=sha256(_encode(turn["rule"])).hexdigest(), reason="")
        try:
            session = stack.enter_context(gate.admit(bank, turn["rule"]))
            result["ruleDigest"] = session[1]
            row["status"] = "accepted"
        except ExamError as err:
            if err.status == "unavailable":
                raise
            row.update(status=err.status, reason=str(err)[:2000])
            if err.status == "debt":
                row["obligations"] = turn["rule"]["obligations"]
        result["turns"].append(row)
    if session is not None:
        result["status"] = "accepted"
    elif len(result["turns"]) < cal.BUDGET["ruleTurns"] and result["remainingOutput"]:
        result["status"] = "repair"
    else:
        result["status"] = "unproved"
    return result, session


def _finish(bank, spec, result, session, source):
    # Always use the same schedule. No caller-selected code or dynamic split.
    codes = cal.plan()["pairs"][spec["pair"] - 1]["tables"]
    result["programDigest"] = sha256(source).hexdigest()
    if session is not None:
        cases = examsearch.run(session, source, codes)
        for case in cases:
            case.update(growing=False, result="true" if case["status"] == "proved" else "unknown")
        proved = any(c["status"] == "proved" for c in cases)
        result.update(cases=cases, status="proved" if proved else "miss", credit=proved)
    else:
        # Probe only the last test, without its proof or any prior session.
        rule = spec["turns"][-1]["rule"]
        check = rule.get("check") if type(rule) is dict else None
        try:
            result.update(examprobe.run(bank, check, source, codes))
        except ExamError as err:
            if err.status == "unavailable":
                raise
            result.update(status="inconclusive", reason=str(err)[:1500])
    return result


def init_journal(db):
    db.execute("""CREATE TABLE IF NOT EXISTS attempts (
        pair INTEGER, arm TEXT, step INTEGER, spec BLOB, program BLOB, result BLOB)""")


def _record(db, spec, result, program):
    db.execute("INSERT INTO attempts VALUES (?, ?, ?, ?, ?, ?)",
               (spec["pair"], spec["arm"], len(spec["turns"]), _encode(spec),
                program, _encode(result)))


def _resume(db, spec):
    key = (spec["pair"], spec["arm"])
    old = db.execute("""SELECT spec, program, result FROM attempts
        WHERE pair=? AND arm=? ORDER BY step DESC, rowid DESC LIMIT 1""", key).fetchone()
    if old is None:
        return
    raw, program, result = old
    if program is not None:
        raise ValueError("this attempt already used its finder")
    prior = json.loads(raw)["turns"]
    turns = spec["turns"]
    if _encode(turns[:len(prior)]) != _encode(prior):
        raise ValueError("cannot rewrite an earlier turn")
    if len(turns) == len(prior) and "finder" not in spec:
        raise ValueError("provide another turn or attach the finder")
    saved = json.loads(result)
    if len(turns) > len(prior) and saved["status"] != "repair":
        raise ValueError("no more compilation turns permitted")
    return saved


def _check_replay(saved, result):
    if saved is None:
        return
    prior = saved["turns"]
    current = result["turns"][:len(prior)]
    if ([t["status"] for t in current] != [t["status"] for t in prior]
            or saved.get("ruleDigest") not in (None, result.get("ruleDigest"))):
        raise ValueError("earlier verdict or rule digest changed during replay")


def attempt(path, journal, search_path=None, *, bank=None):
    """Replay a transcript from scratch. No previous verdict can confer credit."""
    spec = gate.load(path, 1 << 20)
    validate(spec, search_path is not None)
    with closing(sqlite3.connect(journal)) as db, db, ExitStack() as stack:
        if db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='campaign'").fetchone():
            raise ValueError("dry-run journals are read-only after creation")
        init_journal(db)
        # A local writer may extend a prefix, never fork or reopen a closed slot.
        db.execute("BEGIN IMMEDIATE")
        saved = _resume(db, spec)
        if bank is None:
            bank = stack.enter_context(gate.library())
        result, session = _compile(bank, spec, stack)
        _check_replay(saved, result)
        program = None
        if search_path is not None:
            try:
                program = examsearch.read_program(search_path)
            except ExamError as err:
                if err.status == "unavailable":
                    raise
                program = b""  # Invalid finder still consumes the only slot.
                result.update(status=err.status, reason=str(err)[:1500])
            else:
                _finish(bank, spec, result, session, program)
        _record(db, spec, result, program)
    return result


def history(path):
    """Inspect the latest saved revision in each slot, without executing it."""
    with closing(sqlite3.connect(path.resolve().as_uri()+"?mode=ro", uri=True)) as db:
        rows = db.execute("""SELECT spec, program, result FROM attempts
            WHERE rowid IN (SELECT MAX(rowid) FROM attempts GROUP BY pair, arm)
            ORDER BY pair, arm""")
        return [dict(transcript=json.loads(spec), program=None if program is None else program.decode(),
                     outcome=json.loads(result)) for spec, program, result in rows]


def practice():
    """Three supplied controls with fictional token counts, replayed entirely offline."""
    from tempfile import TemporaryDirectory
    from pathlib import Path

    items = []
    with TemporaryDirectory(prefix="exam-rehearsal-") as tmp, gate.library() as bank:
        db = Path(tmp) / "practice.sqlite"
        for name, status in (("repair", "proved"), ("lead", "review"), ("refuted", "refuted")):
            finder = "EraseSearch.lean" if name == "repair" else "EmptySearch.lean"
            result = attempt(gate.HERE/(name+".json"), db, gate.HERE/finder, bank=bank)
            if result["status"] != status or result["credit"] != (status == "proved"):
                raise RuntimeError(f"{name} control changed: {result}")
            # Exclude compiler formatting and host paths from the frozen report.
            for row in result["turns"]:
                row["reason"] = {"rejected": "The supplied proof has the wrong type.",
                                 "debt": "The all-input implication remains unproved.",
                                 "accepted": ""}[row["status"]]
            items.append(dict(id=name, **result))
        if len(history(db)) != 3:
            raise RuntimeError("missing practice record")
    return items
