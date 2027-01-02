"""One-shot Responses metering. No credentials, transport or automatic retry.

One campaign per new SQLite file. Commit the maximum debit *before*
dispatch. An ambiguous request is never retried or silently refunded.
All monetary amounts are integer microdollars at the quoted uncached rates.
"""
from contextlib import closing, contextmanager
import json
import os
import sqlite3
from time import monotonic_ns

from .examcalibration import BUDGET
from .examhttp import HTTPRefusal, TransportTimeout


class Halt(RuntimeError):
    """A reconciliation or budget problem ends the entire run."""


def _failure_reason(stage, error):
    """Private campaign reason. Never stringify a client exception."""
    if isinstance(error, HTTPRefusal):
        labels = "".join(f" {k}={v}" for k, v in error.identifiers.items())
        return f"{stage} HTTP {error.status}{labels}"
    if isinstance(error, (TransportTimeout, TimeoutError)):
        return f"{stage} timeout"
    return "preflight unavailable" if stage == "preflight" else "ambiguous response"


def _json(obj):
    return json.dumps(obj, allow_nan=False, sort_keys=True, separators=(",", ":"))


def _object(value):
    if not isinstance(value, dict):
        value = value.model_dump(mode="json")
    if not isinstance(value, dict):
        raise Halt("invalid response")
    return value


def _integer(x, low, high):
    return type(x) is int and low <= x <= high


def _cost(inputs, outputs):
    return BUDGET["inputRate"] * inputs + BUDGET["outputRate"] * outputs


def _usage(reply, counted, maximum):
    if reply.get("model") != BUDGET["model"] or reply.get("service_tier") != "default":
        raise Halt("model or service tier changed")
    usage = reply.get("usage")
    if not isinstance(usage, dict):
        raise Halt("missing usage")
    inp, out = usage.get("input_tokens"), usage.get("output_tokens")
    cache = usage.get("input_tokens_details")
    if not isinstance(cache, dict) or any(not _integer(cache.get(k), 0, 0)
                                          for k in ("cached_tokens", "cache_write_tokens")):
        raise Halt("unexpected or missing cache accounting")
    details = usage.get("output_tokens_details")
    reasoning = details.get("reasoning_tokens") if isinstance(details, dict) else None
    total = usage.get("total_tokens")
    if (not _integer(inp, counted, counted) or not _integer(out, 1, maximum)
            or not _integer(total, inp+out, inp+out) or not _integer(reasoning, 0, out)):
        raise Halt("usage disagrees with preflight or limits")
    return dict(inputTokens=inp, outputTokens=out, reasoningTokens=reasoning,
                chargedMicros=_cost(inp, out), heldMicros=0)


def _partial(reply):
    """Only visible assistant fragments belong in the private dispatch record."""
    items = reply.get("output")
    if not isinstance(items, list):
        return ""
    return "".join(part["text"] for msg in items
                   if isinstance(msg, dict) and msg.get("type") == "message"
                   and msg.get("role") == "assistant" and isinstance(msg.get("content"), list)
                   for part in msg["content"]
                   if isinstance(part, dict) and part.get("type") == "output_text"
                   and isinstance(part.get("text"), str))


def _answer(reply):
    """Extract the visible answer only. Never feed partial output to Lean."""
    if reply.get("status") == "incomplete":
        return "incomplete", ""
    if reply.get("status") != "completed" or reply.get("error") is not None:
        return "failed", ""
    items = reply.get("output")
    if not isinstance(items, list) or not all(isinstance(x, dict) for x in items):
        return "malformed", ""
    messages = [x for x in items if x.get("type") != "reasoning"]
    if len(messages) != 1:
        return "malformed", ""
    message = messages[0]
    parts = message.get("content")
    if (message.get("type") != "message" or message.get("role") != "assistant"
            or message.get("status") != "completed"
            or not isinstance(parts, list) or len(parts) != 1
            or not isinstance(parts[0], dict) or parts[0].get("type") != "output_text"
            or not isinstance(parts[0].get("text"), str)):
        return "malformed", ""
    return "received", parts[0]["text"]


def _report(db, detailed=False):
    scenario, limit, status, reason = db.execute(
        "SELECT scenario, ceiling, status, reason FROM campaign").fetchone()
    calls = []
    for raw, req, answer, ms, receipt in db.execute(
            "SELECT event, request, answer, elapsed, receipt FROM dispatch ORDER BY rowid"):
        row = json.loads(raw)
        if detailed:
            receipt = json.loads(receipt) if receipt else None
            # Partial text stays in SQLite, even for the detailed CLI.
            if receipt and receipt.get("status") == "incomplete":
                answer = ""
            row.update(request=json.loads(req), answer=answer, elapsedMs=ms, receipt=receipt)
        calls.append(row)
    charged = sum(c["chargedMicros"] for c in calls)
    held = sum(c["heldMicros"] for c in calls)
    return dict(scenario=scenario, status=status, reason=reason, limitMicros=limit,
                chargedMicros=charged, heldMicros=held, availableMicros=limit-charged-held,
                calls=calls, spent=None if scenario == "live-pilot" else 0)


def inspect(path):
    """Read a pilot or rehearsal journal, including reservations left by an interruption."""
    with closing(sqlite3.connect(path.resolve().as_uri()+"?mode=ro", uri=True)) as db:
        return _report(db, detailed=True)


@contextmanager
def journal(path, scenario, limit):
    if not _integer(limit, 1, 2**63-1):
        raise ValueError("invalid campaign limit")
    # No continuation after a crash. In particular, never repeat a request
    # just because its receipt was not durably written.
    fd = os.open(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
    os.close(fd)
    with closing(sqlite3.connect(path)) as db:
        with db:
            db.execute("PRAGMA synchronous=FULL")
            db.execute("""CREATE TABLE campaign (
                scenario TEXT, ceiling INTEGER, status TEXT, reason TEXT, budget TEXT)""")
            db.execute("""CREATE TABLE dispatch (
                pair INTEGER, arm TEXT, kind TEXT, turn INTEGER, request TEXT, event TEXT,
                answer TEXT, elapsed INTEGER, receipt TEXT, UNIQUE(pair,arm,kind,turn))""")
            db.execute("INSERT INTO campaign VALUES (?, ?, 'running', '', ?)",
                       (scenario, limit, _json(BUDGET)))
        try:
            yield db
        except BaseException:
            with db:
                db.execute("UPDATE campaign SET status='halted', reason='interrupted' WHERE status='running'")
            raise


class Meter:
    """Shared accounting for rehearsals and the one-shot launcher."""

    def __init__(self, db, client):
        self.db = db
        self.live = db.execute("SELECT scenario FROM campaign").fetchone()[0] == "live-pilot"
        self.api = client.with_options(max_retries=0).responses

    def finish(self, status, reason):
        with self.db:
            self.db.execute("UPDATE campaign SET status=?, reason=? WHERE status='running'",
                            (status, reason))
        return _report(self.db)

    def _check(self, row):
        """Check before preflight, then repeat inside the reservation transaction."""
        report = _report(self.db)
        if report["status"] != "running" or report["heldMicros"]:
            raise Halt("campaign stopped or unreconciled")
        available = report["availableMicros"] - row["reservedMicros"]
        if available < 0:
            raise Halt("insufficient budget")
        # The two stages have independent, nontransferable output balances.
        old = [c for c in report["calls"]
               if (c["pair"], c["arm"]) == (row["pair"], row["arm"])]
        if any(c["outcome"] == "incomplete" for c in old):
            raise Halt("incomplete reply closed this attempt")
        kind = row["kind"]
        if kind == "rule":
            if any(c["kind"] == "finder" or c["outcome"] == "accepted" for c in old):
                raise Halt("rule stage is closed")
        elif not old:
            raise Halt("finder requires an earlier rule")
        stage = [c for c in old if c["kind"] == kind]
        if row["turn"] != len(stage)+1:
            raise Halt(f"{kind} turns must be consecutive")
        if (kind == "finder" and stage and
                stage[-1]["outcome"] not in ("rejected", "resource", "malformed")):
            raise Halt("finder repair requires a failed draft")
        prefix = "rule" if kind == "rule" else "search"
        if row["maxOutput"] + sum(c["outputTokens"] for c in stage) > BUDGET[prefix+"Output"]:
            raise Halt("shared output allowance exceeded")
        return available

    def _reserve(self, row, request):
        with self.db:
            self.db.execute("BEGIN IMMEDIATE")
            available = self._check(row)
            row.update(availableMicros=available, heldMicros=row["reservedMicros"],
                       chargedMicros=0, inputTokens=None, outputTokens=None,
                       reasoningTokens=None, outcome="reserved")
            cursor = self.db.execute("""INSERT INTO dispatch
                (pair, arm, kind, turn, request, event) VALUES (?, ?, ?, ?, ?, ?)""",
                (row["pair"], row["arm"], row["kind"], row["turn"], _json(request), _json(row)))
            return cursor.lastrowid

    def _record_dispatch(self, ident, row, answer, elapsed, receipt):
        with self.db:
            self.db.execute("""UPDATE dispatch SET event=?, answer=?, elapsed=?, receipt=?
                WHERE rowid=?""", (_json(row), answer, elapsed,
                                    None if receipt is None else _json(receipt), ident))

            if row["outcome"] == "incomplete":
                # Commit the stop with the receipt, before any new preflight.
                calls = _report(self.db)["calls"]
                if len(calls) == 2 and all(c["outcome"] == "incomplete" for c in calls):
                    self.db.execute("""UPDATE campaign SET status='halted',
                        reason='first two replies incomplete' WHERE status='running'""")

    def stopped(self):
        return self.db.execute("SELECT status FROM campaign").fetchone()[0] != "running"

    def verdict(self, row, outcome):
        key = (row["pair"], row["arm"], row["kind"], row["turn"])
        with self.db:
            raw, = self.db.execute("SELECT event FROM dispatch WHERE pair=? AND arm=? AND kind=? AND turn=?",
                                   key).fetchone()
            event = json.loads(raw)
            if event["outcome"] == "incomplete":
                raise Halt("cannot score an incomplete reply")
            event["outcome"] = outcome
            self.db.execute("UPDATE dispatch SET event=? WHERE pair=? AND arm=? AND kind=? AND turn=?",
                            (_json(event), *key))
        row["outcome"] = outcome

    def request(self, pair, arm, kind, turn, max_output, render, history=()):
        """Count complete inputs, trimming only the oldest cross-attempt history."""
        prefix = "rule" if kind == "rule" else "search"
        if (kind not in ("rule", "finder") or arm not in ("feedback", "retry")
                or not _integer(pair, 1, BUDGET["pilot"])
                or not _integer(turn, 1, BUDGET[prefix+"Turns"])):
            raise Halt("invalid pilot slot")
        cap = BUDGET[prefix + ("FirstOutput" if turn == 1 else "Output")]
        if not _integer(max_output, 1, cap):
            raise Halt("invalid output allowance")
        limit = BUDGET[prefix+"Input"]
        reserve = _cost(limit, max_output)
        row = dict(pair=pair, arm=arm, kind=kind, turn=turn, maxOutput=max_output,
                   reservedMicros=reserve)
        self._check(row)
        if kind != "rule" or arm != "feedback":
            history = ()
        while True:
            prompt = render(history)
            base = dict(model=BUDGET["model"], instructions=prompt["instructions"],
                        input=prompt["input"], tools=[])
            try:
                counted = _object(self.api.input_tokens.count(**base)).get("input_tokens")
            except Exception as err:
                # No dispatch exists yet. The campaign records the reason.
                raise Halt(_failure_reason("preflight", err)) from None
            if not _integer(counted, 1, 2**31-1):
                raise Halt("invalid input count")
            if counted <= limit:
                break
            if not history:
                return None, ""
            history = history[1:]
        # Explicit mode without breakpoints prevents implicit paid cache writes.
        request = dict(**base, max_output_tokens=max_output, store=False, stream=False,
                       prompt_cache_options={"mode": "explicit"},
                       truncation="disabled", reasoning={"effort": "medium"}, service_tier="default")
        row.update(history=len(history), countedInput=counted)
        ident = self._reserve(row, request)
        start = monotonic_ns()
        try:
            reply = _object(self.api.create(**request))
        except Exception as err:
            # An HTTP refusal explains the stop but is not a usage receipt.
            # Leave the entire durable reservation untouched.
            elapsed = (monotonic_ns()-start)//1_000_000
            row["outcome"] = "transport-error"
            receipt = (dict(httpStatus=err.status, error=err.identifiers)
                       if isinstance(err, HTTPRefusal) else None)
            self._record_dispatch(ident, row, "", elapsed, receipt)
            raise Halt(_failure_reason("generation", err)) from None
        elapsed = (monotonic_ns()-start)//1_000_000
        receipt = {k: reply.get(k) for k in ("id", "model", "status", "service_tier", "usage",
                                              "incomplete_details")}
        outcome, answer = _answer(reply)
        try:
            row.update(_usage(reply, counted, max_output))
        except Halt as err:
            outcome, reason = "unreconciled", str(err)
        else:
            reason = None
            row["availableMicros"] += reserve-row["chargedMicros"]
        row["outcome"] = outcome
        private = _partial(reply) if receipt["status"] == "incomplete" else answer
        self._record_dispatch(ident, row, private, elapsed, receipt)
        if reason:
            raise Halt(reason)
        if outcome == "failed":
            raise Halt("provider failure")
        return row, answer
