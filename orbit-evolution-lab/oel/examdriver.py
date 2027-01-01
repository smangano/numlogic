"""Run the proposed pilot locally. The only wired transport is FakeClient."""
from contextlib import ExitStack
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from . import examattempt as trial, examcalibration as cal, examiner as gate
from . import examfake, exammeter, examprompts, examsearch
from .examsandbox import ExamError

SCENARIOS = ("normal", "bad-json", "cutoff", "missing-usage", "cap", "pilot")
B = cal.BUDGET


def _rule(text):
    """Keep malformed completions out of Lean, even when partially parseable."""
    try:
        if len(text.encode()) > 65536:
            return None
        obj = json.loads(text, object_pairs_hook=gate._object)
        if (type(obj) is dict and set(obj) == {"check", "proof", "obligations"}
                and isinstance(obj["check"], str) and isinstance(obj["proof"], str)
                and type(obj["obligations"]) is list
                and all(isinstance(x, str) for x in obj["obligations"])
                and len(trial._encode(obj)) <= 65536):
            return obj
    except (ValueError, RecursionError):
        pass
    return None


def _tokens(call):
    return {key: call[key] for key in ("inputTokens", "outputTokens")}


def _attempt(bank, meter, pair, arm, history):
    """Keep one generic proof alive until the only finder finishes."""
    spec = dict(pair=pair, arm=arm, turns=[])
    turns = []
    previous, session, obj, program = None, None, None, None
    left, status = B["ruleOutput"], "unproved"
    with ExitStack() as stack:
        for turn in range(1, B["ruleTurns"]+1):
            if left < 16:  # Do not request a fragment after budget exhaustion.
                break
            def render(older):
                return examprompts.rule(turn, left, previous=previous, history=older)
            call, text = meter.request(pair, arm, "rule", turn, left, render, history)
            if call is None:
                status = "context"
                break
            left -= call["outputTokens"]  # Includes the provider's reasoning tokens.
            obj = _rule(text) if call["outcome"] == "received" else None
            draft = dict(**_tokens(call), rule=obj)
            spec["turns"].append(draft)
            if obj is None:
                state = "incomplete" if call["outcome"] == "incomplete" else "malformed"
                note = dict(**_tokens(call), status=state, reason="No complete rule object.")
            else:
                single = dict(pair=pair, arm=arm, turns=[draft])
                compiled, session = trial._compile(bank, single, stack)
                note = compiled["turns"][0]
            turns.append(note)
            meter.verdict(call, note["status"])
            previous = dict(rule=obj, status=note["status"], reason=note["reason"])
            if session is not None:
                status = "accepted"
                break

        # No raw evidence or evaluation diagnostic can flow into a prompt.
        check = obj["check"] if obj else ""
        if status != "context":
            try:
                gate.screen_term("check", check)
            except ExamError:
                status = "unproved"
            else:
                call, text = meter.request(pair, arm, "finder", 1, B["searchOutput"],
                                           lambda _: examprompts.finder(check))
                if call is None:
                    status = "context"
                else:
                    spec["finder"] = _tokens(call)
                    if call["outcome"] != "received":
                        status = call["outcome"]
                    else:
                        try:
                            program = examsearch.program(text.encode())
                        except (ExamError, UnicodeError):
                            status = "malformed"

        result = trial._ledger(spec)
        result.update(turns=turns, status=status)
        if session is not None:
            result["ruleDigest"] = session[1]
        if program is not None:
            trial._finish(bank, spec, result, session, program)
        if "finder" in spec:
            meter.verdict(call, result["status"])
        with meter.db:
            trial._record(meter.db, spec, result, program)
        return dict(rule=obj, status=result["status"],
                    finder=None if program is None else program.decode())


def _schedule(scenario):
    if scenario not in SCENARIOS:
        raise ValueError("unknown rehearsal")
    if scenario != "pilot":
        yield 1, "feedback"
        return
    for item in cal.plan()["pairs"][:B["pilot"]]:
        if item["stage"] != "pilot" or item["tables"] != [0]:
            raise exammeter.Halt("unexpected schedule")
        first = item["first"]
        yield item["pair"], first
        yield item["pair"], ("feedback" if first == "retry" else "retry")


def _run(db, scenario, bank):
    # There is no dynamic provider selection, SDK import or credential access.
    meter = exammeter.Meter(db, examfake.FakeClient(scenario))
    history = []
    try:
        for pair, arm in _schedule(scenario):
            outcome = _attempt(bank, meter, pair, arm, history if arm == "feedback" else ())
            if arm == "feedback":
                history.append(outcome)
    except (exammeter.Halt, ExamError) as err:
        return meter.finish("halted", str(err)[:500])
    return meter.finish("completed", "end of simulated schedule")


def simulate(path, scenario, *, bank=None):
    """Create one exclusive simulation journal. No paid mode exists."""
    if scenario not in SCENARIOS:
        raise ValueError("unknown rehearsal")
    limit = cal.estimate(B["pilot"]) if scenario == "pilot" else cal.estimate(1)//B["arms"]
    if scenario == "cap":
        limit = B["ruleInput"]*B["inputRate"] + B["ruleOutput"]*B["outputRate"] - 1
    with exammeter.journal(path, scenario, limit) as db:
        trial.init_journal(db)
        if bank is not None or scenario in ("cap", "cutoff", "missing-usage"):
            # These scripted cases never return a complete, metered answer.
            return _run(db, scenario, bank)
        with gate.library() as library:
            return _run(db, scenario, library)


def controls():
    """Regenerate a portable report. Exclude host paths and elapsed times."""
    runs = []
    with TemporaryDirectory(prefix="oel-meter-") as tmp, gate.library() as bank:
        for scenario in SCENARIOS:
            path = Path(tmp)/(scenario+".sqlite")
            report = simulate(path, scenario, bank=bank)
            _check(report, trial.history(path))
            runs.append(report)
    return dict(version=1, model=B["model"], spent=0, approvedPairs=0, runs=runs)


def _check(report, rows):
    scenario = report["scenario"]
    expected = {
        "normal": ["accepted", "proved"],
        "bad-json": ["malformed", "accepted", "proved"],
        "cutoff": ["incomplete"],
        "missing-usage": ["unreconciled"],
        "cap": [],
        "pilot": ["rejected", "accepted", "proved"] * 8,
    }
    status = "halted" if scenario in ("cap", "missing-usage") else "completed"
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
