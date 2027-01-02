"""The shared pilot loop. The d2 CLI and simulations use only FakeClient."""
from contextlib import ExitStack
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from . import examattempt as trial, examcalibration as cal, examiner as gate
from . import examfake, exammeter, examprompts, examsearch
from .examsandbox import ExamError

SCENARIOS = ("normal", "bad-json", "cutoff", "all-cutoff", "missing-usage", "cap", "pilot")
B = cal.BUDGET


def _parse_rule(text):
    """Return a complete rule or a local parser diagnostic, never a partial rule."""
    try:
        if len(text.encode()) > 65536:
            return None, "Rule JSON exceeds 64 KiB."
        obj = json.loads(text, object_pairs_hook=gate._object)
        if not (type(obj) is dict and set(obj) == {"check", "proof", "obligations"}
                and isinstance(obj["check"], str) and isinstance(obj["proof"], str)
                and type(obj["obligations"]) is list
                and all(isinstance(x, str) for x in obj["obligations"])):
            return None, "Expected check and proof strings and an obligations array of strings."
        if len(trial._encode(obj)) > 65536:
            return None, "Encoded rule exceeds 64 KiB."
        return obj, ""
    except json.JSONDecodeError as err:
        return None, f"JSON line {err.lineno}, column {err.colno}: {err.msg}"
    except UnicodeError:
        return None, "Rule contains invalid Unicode."
    except RecursionError:
        return None, "JSON nesting is too deep."
    except ValueError as err:
        return None, "Duplicate JSON key." if str(err) == "duplicate key" else "Invalid JSON value."


def _rule(text):
    return _parse_rule(text)[0]


def _tokens(call):
    return {key: call[key] for key in ("inputTokens", "outputTokens")}


def _finder(meter, spec, check):
    """Offer one repair for a failed synthetic run. No target evaluation here."""
    notes = []
    previous = None
    left = B["searchOutput"]
    for turn in range(1, B["searchTurns"]+1):
        def render(_):
            return examprompts.finder(check, turn, left, previous)
        cap = B["searchFirstOutput"] if turn == 1 else left
        call, text = meter.request(spec["pair"], spec["arm"], "finder", turn, cap, render)
        if call is None:
            return notes, "context", None, None
        left -= call["outputTokens"]
        if call["outcome"] == "incomplete":
            spec["cutoff"] = dict(kind="finder", **_tokens(call))
            return notes, "incomplete", None, None
        spec.setdefault("finderTurns", []).append(_tokens(call))
        note = dict(**_tokens(call), status="malformed", reason="No complete finder program.")
        notes.append(note)
        if call["outcome"] == "received":
            try:
                program = examsearch.program(text.encode())
                note["sourceDigest"] = sha256(program).hexdigest()
                examsearch.smoke(program)
            except ExamError as err:
                if err.status not in ("rejected", "resource"):
                    raise
                note.update(status=err.status, reason=str(err))
            else:
                note.update(status="frozen", reason="")
                meter.verdict(call, "frozen")
                return notes, "frozen", program, call
        meter.verdict(call, note["status"])
        previous = dict(source=text, status=note["status"], reason=note["reason"])
    return notes, notes[-1]["status"], None, None


def _attempt(bank, meter, pair, arm, history):
    """Keep one generic proof alive until the first usable finder is frozen."""
    spec = dict(pair=pair, arm=arm, turns=[])
    turns = []
    previous, session, obj, program = None, None, None, None
    left, status = B["ruleOutput"], "unproved"
    with ExitStack() as stack:
        for turn in range(1, B["ruleTurns"]+1):
            if left < 16:  # Do not request a fragment after budget exhaustion.
                break
            def render(older):
                return examprompts.rule(turn, left, previous=previous, history=older, warmup=True)
            cap = B["ruleFirstOutput"] if turn == 1 else left
            call, text = meter.request(pair, arm, "rule", turn, cap, render, history)
            if call is None:
                status = "context"
                break
            left -= call["outputTokens"]  # Includes the provider's reasoning tokens.
            if call["outcome"] == "incomplete":
                spec["cutoff"] = dict(kind="rule", **_tokens(call))
                status = "incomplete"
                break
            obj, reason = (_parse_rule(text) if call["outcome"] == "received"
                           else (None, "No complete rule object."))
            draft = dict(**_tokens(call), rule=obj)
            spec["turns"].append(draft)
            if obj is None:
                note = dict(**_tokens(call), status="malformed", reason=reason)
            else:
                single = dict(pair=pair, arm=arm, turns=[draft])
                compiled, session = trial._compile(bank, single, stack)
                note = compiled["turns"][0]
            turns.append(note)
            previous = dict(rule=obj, status=note["status"], reason=note["reason"])
            if call["outcome"] == "received" and obj is None:
                # Only expose this attempt's own complete but unparseable reply.
                previous["raw"] = text
            meter.verdict(call, note["status"])
            if session is not None:
                status = "accepted"
                break

        # No evaluation results may influence which program is frozen.
        finder_notes = []
        check = obj["check"] if obj else ""
        if status not in ("context", "incomplete"):
            try:
                gate.screen_term("check", check)
            except ExamError:
                status = "unproved"
            else:
                finder_notes, status, program, last_call = _finder(meter, spec, check)

        result = trial._ledger(spec)
        result.update(turns=turns, finderTurns=finder_notes, status=status)
        if meter.live:
            result["spent"] = None  # Provider billing must be checked separately.
        if session is not None:
            result["ruleDigest"] = session[1]
        if program is not None:
            trial._finish(bank, spec, result, session, program)
            meter.verdict(last_call, result["status"])
        with meter.db:
            trial._record(meter.db, spec, result, program)
        # Do not let the solver contract or a program leak into later rule drafts.
        return dict(rule=obj, status=result["status"])


def _schedule(scenario):
    if scenario not in SCENARIOS:
        raise ValueError("unknown rehearsal")
    if scenario not in ("pilot", "all-cutoff"):
        yield 1, "feedback"
        return
    for item in cal.plan()["pairs"][:B["pilot"]]:
        if item["stage"] != "pilot" or item["tables"] != [0]:
            raise exammeter.Halt("unexpected schedule")
        first = item["first"]
        yield item["pair"], first
        yield item["pair"], ("feedback" if first == "retry" else "retry")


def _drive(db, scenario, bank, client):
    meter = exammeter.Meter(db, client)
    if meter.live and scenario != "pilot":
        raise ValueError("only the synthetic pilot may run live")
    history = []
    try:
        for pair, arm in _schedule(scenario):
            outcome = _attempt(bank, meter, pair, arm, history if arm == "feedback" else ())
            if meter.stopped():
                break
            if arm == "feedback" and outcome["status"] != "incomplete":
                history.append(outcome)
    except (exammeter.Halt, ExamError) as err:
        return meter.finish("halted", str(err)[:500])
    return meter.finish("completed", "end of pilot" if meter.live else "end of simulated schedule")


def simulate(path, scenario, *, bank=None):
    """Create one exclusive simulation journal. No paid mode here."""
    if scenario not in SCENARIOS:
        raise ValueError("unknown rehearsal")
    limit = (cal.estimate(B["pilot"]) if scenario in ("pilot", "all-cutoff")
             else cal.estimate(1)//B["arms"])
    if scenario == "cap":
        limit = B["ruleInput"]*B["inputRate"] + B["ruleFirstOutput"]*B["outputRate"] - 1
    with exammeter.journal(path, scenario, limit) as db:
        trial.init_journal(db)
        client = examfake.FakeClient(scenario)
        if bank is not None or scenario in ("cap", "missing-usage", "cutoff", "all-cutoff"):
            # These scripted cases never return a complete, metered answer.
            return _drive(db, scenario, bank, client)
        with gate.library() as library:
            return _drive(db, scenario, library, client)


def controls():
    """Regenerate a portable report. Exclude host paths and elapsed times."""
    runs = []
    with TemporaryDirectory(prefix="oel-meter-") as tmp, gate.library() as bank:
        for scenario in SCENARIOS:
            path = Path(tmp)/(scenario+".sqlite")
            report = simulate(path, scenario, bank=bank)
            _check(report, trial.history(path))
            if scenario == "pilot":
                _check_prompts(exammeter.inspect(path)["calls"])
            elif scenario == "bad-json":
                request = exammeter.inspect(path)["calls"][1]["request"]
                repair = json.loads(request["input"].split("Previous draft in this attempt\n")[-1])
                if repair.get("raw") != '{"check":' or "JSON line 1" not in repair.get("parser", ""):
                    raise RuntimeError("missing JSON repair details")
            runs.append(report)
    return dict(version=3, model=B["model"], spent=0, approvedPairs=0, runs=runs)


def _check_prompts(calls):
    """Scripted success alone cannot show that a proposer saw a useful diagnostic."""
    for c in calls:
        text = c["request"]["input"]
        if c["kind"] == "rule":
            if c["request"]["instructions"] != examprompts.examples(warmup=True)["initial"]["instructions"]:
                raise RuntimeError("wrong warm-up objective")
            expected = c["pair"]-1 if c["arm"] == "feedback" else 0
            if (text.count("Earlier attempt") != expected or
                    any(s in text for s in ("missingData", "def search", "ExamLP"))):
                raise RuntimeError("unexpected cross-attempt information")
        elif c["turn"] == 2:
            if "submission.finder:1:68: error:" not in text or "Unknown identifier" not in text:
                raise RuntimeError("missing synthetic finder diagnostic")


def _check(report, rows):
    scenario = report["scenario"]
    expected = {
        "normal": ["accepted", "proved"],
        "bad-json": ["malformed", "accepted", "proved"],
        "cutoff": ["incomplete"],
        "all-cutoff": ["incomplete", "incomplete"],
        "missing-usage": ["unreconciled"],
        "cap": [],
        "pilot": ["rejected", "accepted", "rejected", "proved"] * 8,
    }
    status = "halted" if scenario in ("cap", "missing-usage", "all-cutoff") else "completed"
    outcomes = [c["outcome"] for c in report["calls"]]
    credits = sum(r["outcome"]["credit"] for r in rows)
    if (outcomes != expected[scenario] or report["status"] != status
            or credits != outcomes.count("proved") or report["availableMicros"] < 0
            or (report["heldMicros"] > 0) != (scenario == "missing-usage")):
        raise RuntimeError(f"unexpected {scenario} rehearsal: {report}")
    for row in rows:
        r = row["outcome"]
        charged = sum(c["chargedMicros"] for c in report["calls"]
                      if (c["pair"], c["arm"]) == (r["pair"], r["arm"]))
        if charged != r["estimatedMicros"]:
            raise RuntimeError("examiner and meter totals differ")
