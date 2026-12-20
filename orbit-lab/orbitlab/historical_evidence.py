"""Cross-check the fast screen with M03 and revisit all misses of the nine cases."""

from collections import Counter

from .analysis import analyze
from .comparison import compare
from .historical_sample import DEADLINE, LARGE, SMALL, SPECIAL
from .historical_sweep import first_miss, misses
from .manifest import digest
from .rules import Rule, _tree


HORIZON, CAP = 20000, 4000
# Match the exact unsimplified failing tree AND the seed covered by the text.
# A cap breach on another start does not extend a written argument to it.
_ARGUMENTS = {
    3533: (1225, "f1692a6fc6fe47c1af3bf0f4c973369857a75493739d40123385035da7d38d13",
           "c60230b0a42a4014b962eb398403c6b6c2c10977/MESSAGE_BOARD.md#L8501"),
    3729: (504, "0b5419e7cb80e75855796301e6284735f41535f922a634ec8ff425d94f64f9d9",
           "6b37b99287f30cd15d7322a6bf8097c74a5f2fd3/notes/orbit-feedback-design.md#why-504-doubles-forever"),
}


def certifies_3729_doubling(rule: Rule, seed: int) -> bool:
    """Check the bit supports in the written 3729 argument for every k >= 0.

    At x = seed << k the left XOR is 2*x. If the seed's low three bits
    are clear, adding 7 to x just sets those bits. The other two blocks,
    x and x << 6, move together. Their disjointness and coverage of 2*x
    at k = 0 are therefore preserved under every common left shift.
    The AND returns 2*x = seed << (k+1), closing the induction.
    """
    if rule.expr != ("and", ("xor", ("add", "x", "x"), ("xor", "x", "x")),
                     ("xor", ("shl", "x", 6), ("add", "x", 7))):
        return False
    if type(seed) is not int or seed <= 0 or seed & 7:
        return False
    shifted = seed << 6
    target = seed << 1
    return (seed & shifted) == 0 and (target & (seed | shifted)) == target


def growth_argument(number, rule, seed):
    """Return a source only for the original tree and the cited start."""
    if number not in _ARGUMENTS:
        return None
    start, fingerprint, path = _ARGUMENTS[number]
    if seed != start or digest(rule.to_dict()["expr"]) != fingerprint:
        return None
    if number == 3729 and not certifies_3729_doubling(rule, seed):
        return None
    return {"seed": seed, "source": "https://github.com/smangano/numlogic/blob/" + path}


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
