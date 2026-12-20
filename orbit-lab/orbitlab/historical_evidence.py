"""Cross-check the fast screen with M03 and revisit all misses of the nine cases."""

from collections import Counter

from . import check_witness
from .analysis import analyze
from .comparison import compare
from .historical_sample import DEADLINE, LARGE, SMALL, SPECIAL
from .historical_sweep import first_miss, misses
from .rules import Rule, _tree


HORIZON, CAP = 20000, 4000


def certifies_3729_doubling(rule: Rule, seed: int) -> bool:
    """Check the exact tree, low zeros, disjoint blocks and coverage of 2x."""
    return check_witness.certifies_3729_doubling(rule.to_dict()["expr"], seed)


def certifies_3533_blocks(rule: Rule, seed: int) -> bool:
    """Check the exact tree, the two initial steps and the stable bit window."""
    return check_witness.certifies_3533_blocks(rule.to_dict()["expr"], seed)


def growth_argument(number, rule, seed):
    """Return a source only for the original tree and the cited start."""
    if number not in check_witness.SOURCES:
        return None
    start, source = check_witness.SOURCES[number]
    checker = {3533: certifies_3533_blocks, 3729: certifies_3729_doubling}[number]
    if seed != start or not checker(rule, seed):
        return None
    return {"seed": seed, "source": source}


def _description(run):
    """Translate M02 evidence into the exact wording of feedback_survivors.fate."""
    if run.stop_reason == "descent":
        return f"descends at {run.ticks}"
    if run.stop_reason == "repetition":
        return f"cycle of period {run.witness.period} entered by step {run.ticks}"
    if run.stop_reason == "bit_limit":
        return f"exceeds 2^{CAP} by step {run.ticks}"
    return f"undecided after {run.ticks} steps"


def follow_up(number, rule, failures):
    """Separate the exact D1000 decision from Claude's capped trajectories."""
    fates = []
    counts = Counter()
    latest = None
    for seed in failures:
        run = analyze(rule.step, seed, DEADLINE, horizon=HORIZON, max_bits=CAP)
        counts[run.stop_reason] += 1
        if run.stop_reason == "descent":
            latest = max(latest or 0, run.ticks)
        if not fates:
            first = {"seed": seed, "stop_reason": run.stop_reason, "ticks": run.ticks}
            if run.stop_reason == "repetition":
                first["period"] = run.witness.period
        fates.append([seed, _description(run)])

    # D32 successes already passed. 3533 can cross the cap at tick 998,
    # so this independent check uses exact integers without a width cutoff.
    passes = next(misses(rule.expr, failures, 1000), None) is None
    argument = None
    kind = "inconclusive"
    if passes:
        kind = "delayed_descent"
    elif counts["repetition"]:
        kind = "cycle"
    elif fates:
        argument = growth_argument(number, rule, first["seed"])
        if argument:
            kind = "growth"
    return fates, {"kind": kind, "passes_1000": passes, "first": first, "observations": dict(counts),
                   "latest_descent": latest, "growth_argument": argument}


def screen(number, proposal, a, b):
    """Small eligibility is known. Keep both first misses even on a non-hit."""
    first = [first_miss(expr, SMALL, LARGE, DEADLINE) for expr in (a, b)]
    probed = [seed is not None and next(misses(expr, SPECIAL), None) is not None
              for expr, seed in zip((a, b), first)]
    persists = fixed = revisit = None
    if first.count(None) == 1:
        bad = Rule("Failing rule", b if first[0] is None else a)
        failures = list(misses(bad.expr, range(SMALL, LARGE)))
        persists = next(misses(bad.expr, failures, 64), None) is not None
        fixed = any(bad.step(seed) == seed for seed in failures)
        if not any(probed) and persists and not fixed:
            revisit = (bad, failures)
    return {"number": number, "proposal": proposal,
            "rules": [_tree(a), _tree(b)],
            "first": first, "probed": probed, "persists_64": persists,
            "fixed": fixed, "fates": None, "passes_1000": None}, revisit


def evidence(record, history):
    """Replay the original edit direction. For hits A always names the failing side."""
    hit = record["first"].count(None) == 1
    labels = ["Parent", "Child"]
    if hit:
        labels = ["A" if seed is not None else "B" for seed in record["first"]]
    parent, child = (Rule(f"Pair {record['number']} {label}", expr)
                     for label, expr in zip(labels, record["rules"]))
    comparison = compare(parent, child, LARGE, DEADLINE, small_cutoff=SMALL, evidence_limit=1)
    return {"number": record["number"], "proposal": record["proposal"], "hit": hit,
            "flagged": record["probed"][0] != record["probed"][1],
            "probed": record["probed"], "persists_64": record["persists_64"],
            "fixed": record["fixed"], "followup": history, "comparison": comparison}
