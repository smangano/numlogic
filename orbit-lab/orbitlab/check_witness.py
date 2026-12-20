"""Check an Orbit Lab v1 witness using only Python 3.9+ and the record.

    python3 -I check_witness.py witness.json

Treat the file as data. Check the original edit, three minimum-miss claims,
first events and any supplied growth certificates. Historical attribution,
IDs, cost accounting, prose and replay commands are outside this check.
"""

import argparse
from decimal import Decimal
import json
import operator
from pathlib import Path


_OPS = {"add": operator.add, "and": operator.and_, "or": operator.or_, "xor": operator.xor}
_SHIFTS = {"shl": operator.lshift, "shr": operator.rshift}
_SIDES = ("parent", "child")
_SOURCE = "https://github.com/smangano/numlogic/blob/"
SOURCES = {
    3533: (1225, _SOURCE + "c60230b0a42a4014b962eb398403c6b6c2c10977/MESSAGE_BOARD.md#L8501"),
    3729: (504, _SOURCE + "6b37b99287f30cd15d7322a6bf8097c74a5f2fd3/notes/orbit-feedback-design.md#why-504-doubles-forever"),
}


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _same(a, b):
    # JSON Booleans and floats must not stand in for integers.
    return json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True)


def _step(expr, depth=0):
    """Interpret the bounded historical grammar, with optional root parity."""
    if expr == "x":
        return lambda x: x
    if type(expr) is int and 1 <= expr <= 7:
        return lambda x: expr
    _require(type(expr) is list and len(expr) == 3, "invalid rule expression")
    op, a, b = expr
    if op == "parity" and depth == 0:
        odd, even = _step(a, 1), _step(b, 1)
        return lambda x: odd(x) if x & 1 else even(x)
    # The optional parity node does not consume any of the three levels.
    depth = max(1, depth)
    _require(depth <= 3, "historical tree too deep")
    left = _step(a, depth + 1)
    if op in _SHIFTS:
        _require(type(b) is int and 1 <= b <= 7, "invalid shift amount")
        shift = _SHIFTS[op]
        return lambda x: shift(left(x), b)
    _require(op in _OPS, "unsupported operator")
    right, combine = _step(b, depth + 1), _OPS[op]
    return lambda x: combine(left(x), right(x))


def certifies_3729_doubling(expr, seed):
    """Low zeros prevent carries. Disjointness and coverage survive a common shift."""
    if expr != ["and", ["xor", ["add", "x", "x"], ["xor", "x", "x"]],
                ["xor", ["shl", "x", 6], ["add", "x", 7]]]:
        return False
    if type(seed) is not int or seed <= 0 or seed & 7:
        return False
    shifted = seed << 6
    target = seed << 1
    return (seed & shifted) == 0 and (target & (seed | shifted)) == target


def _span(expr):
    """Bound every bit index visited from i by [i-left,i+right], plus literal width."""
    if expr == "x":
        return 0, 0, 0
    if type(expr) is int:
        return 0, 0, expr.bit_length()
    op, a, b = expr
    left, right, width = _span(a)
    if op == "shl":
        return left + b, right, width
    if op == "shr":
        return left, right + b, width
    _require(op in ("and", "or", "xor"), "block check requires a carry-free branch")
    return tuple(map(max, (left, right, width), _span(b)))


def certifies_3533_blocks(expr, seed):
    """Check the cited odd branch on P(0), P(4) and every P(m) with m >= 8.

    At m = bound the output position cut sees only ones in x and zeros
    in constant leaves. For m = bound + d, positions through cut are
    unchanged. Positions from cut+d up see the old inputs translated by d
    (no constant or zero-padding boundary is reachable). Intermediate
    positions see the same uniform window as cut. Thus the checked output
    gains exactly d ones, as does P(m+4). See WITNESSES.md for details.
    """
    if type(seed) is not int or expr != [
        "parity", ["or", ["and", "x", ["shr", "x", 7]], ["shl", ["xor", 6, "x"], 4]],
        ["add", ["xor", ["and", "x", 5], 1], ["shr", ["shl", 4, 1], 7]],
    ]:
        return False
    suffix = "001"  # All members are odd. The even branch never runs.

    def pattern(m):
        return int("10011001" + "1" * m + suffix, 2)

    left, right, width = _span(expr[1])
    cut = max(len(suffix), width) + left
    bound = max(8, cut + right + 1 - len(suffix))
    step = _step(expr)
    return seed == pattern(0) and all(step(pattern(m)) == pattern(m + 4)
                                      for m in (0, 4, *range(8, bound + 1)))


def _edit(parent, child):
    """Locate the only differing token, independently of the recorded path."""
    path = []
    shift_amount = False
    while type(parent) is list and type(child) is list:
        diff = [i for i in range(3) if parent[i] != child[i]]
        _require(len(diff) == 1, "expected one edit")
        index = diff[0]
        path.append(index)
        if index == 0:
            before, after = parent[0], child[0]
            if before in _OPS and after in _OPS:
                kind = "operator"
            else:
                _require(before in _SHIFTS and after in _SHIFTS, "invalid operator change")
                kind = "shift_direction"
            break
        shift_amount = index == 2 and parent[0] in _SHIFTS
        parent, child = parent[index], child[index]
    else:
        _require(type(parent) is type(child) is int and abs(parent - child) == 1, "invalid literal edit")
        before, after = parent, child
        kind = "shift_amount" if shift_amount else "literal"
    return {"kind": kind, "path": path, "before": before, "after": after,
            "old_subtree": parent, "new_subtree": child}


def _first_miss(step, deadline):
    for seed in range(2, 4096):
        x = seed
        for _ in range(deadline):
            x = step(x)
            if x < seed:
                break
        else:
            return seed
    return None


def _check_trace(trace, step, side, seed):
    """Derive the first stop from the rule, including every unstored tick."""
    _require(trace["side"] == side and _same(trace["seed"], seed), "wrong trace order or seed")
    limits = [trace["deadline"], trace["horizon"], trace["max_bits"]]
    _require(_same(limits, [32, 20000, 4000]), "wrong observation limits")
    seen, states, cycle = {}, [seed], None
    while True:
        tick, x = len(states) - 1, states[-1]
        if x.bit_length() > 4000:
            reason = "bit_limit"
            break
        if x < seed:
            reason = "descent"
            break
        if x in seen:
            reason = "repetition"
            cycle = {"entry_tick": seen[x], "period": tick - seen[x]}
            break
        if tick == 20000:
            reason = "horizon"
            break
        seen[x] = tick
        states.append(step(x))

    # Three levels of shifts by at most seven cannot exhaust the bit budget
    # by tick 32. A repeated state before then already determines the answer.
    answer = "yes" if reason == "descent" and tick <= 32 else "no"
    observed = [trace[k] for k in ("ticks", "stop_reason", "cycle", "answer")]
    _require(_same(observed, [tick, reason, cycle, answer]), f"incorrect first event for {side} at seed {seed}")
    points = trace["states"]
    ticks = range(tick + 1) if tick <= 128 else (*range(9), 32, 64, tick - 1, tick)
    _require(type(points) is list and len(points) == len(ticks), "missing or extra checkpoints")
    for point, t in zip(points, ticks):
        expected = {"tick": t, "value": str(Decimal(states[t])), "binary": format(states[t], "b")}
        _require(_same(point, expected), f"wrong {side} state for seed {seed} at tick {t}")


def _growth(number, proof, expr, seed, side):
    _require(type(number) is int and number in SOURCES and side == "child", "unsupported growth claim")
    start, source = SOURCES[number]
    _require(start == seed and proof["source"] == source, "wrong growth seed or source")
    if number == 3729:
        kind, checker = "checked_doubling", certifies_3729_doubling
    else:
        kind, checker = "checked_blocks", certifies_3533_blocks
    # Earlier 3533 exports cite the hand argument. Run today's checker on
    # that tree and seed too. Do not interpret the supplied name or prose.
    legacy = number == 3533 and proof["kind"] == "written_blocks" and proof["checker"] is None
    _require(legacy or (proof["kind"] == kind and
                        proof["checker"] == "orbitlab.historical_evidence." + checker.__name__),
             "unexpected growth checker")
    _require(checker(expr, seed), "growth conditions do not hold for this rule")
    return kind


def check(document):
    """Check mathematical evidence without the generator, history or Orbit Lab."""
    try:
        _require(document["format"] == "orbit-lab.witness.v1" and _same(document["cutoff"], 4096),
                 "expected a v1 historical witness")
        pair = document["pair"]
        _require(pair["format"] == "orbit-lab.pair.v1" and
                 all(pair[s]["format"] == "orbit-lab.rule.v1" for s in _SIDES), "wrong pair or rule format")
        exprs = {s: pair[s]["expr"] for s in _SIDES}
        steps = {s: _step(exprs[s]) for s in _SIDES}
        _require(_same(pair["edit"], _edit(exprs["parent"], exprs["child"])), "incorrect edit")

        sweeps, seeds = [], set()
        for deadline in (32, 64, 1000):
            minima = {s: _first_miss(steps[s], deadline) for s in _SIDES}
            sweeps.append({"deadline": deadline, **minima})
            seeds.update(x for x in minima.values() if x is not None)
        _require(_same(document["sweeps"], sweeps), "incorrect first miss or pass")
        _require(seeds and min(seeds) >= 256, "expected a small-range pass and a larger miss")
        traces = document["traces"]
        expected = [(seed, side) for seed in sorted(seeds) for side in _SIDES]
        _require(type(traces) is list and len(traces) == len(expected), "missing or extra traces")
        growth = []
        for trace, (seed, side) in zip(traces, expected):
            _check_trace(trace, steps[side], side, seed)
            if trace["proof"] is not None:
                growth.append(_growth(document["number"], trace["proof"], exprs[side], seed, side))
        return {"verified": True, "scope": "mathematical_claims",
                "traces": len(traces), "growth_checks": growth}
    except (KeyError, TypeError, IndexError, RecursionError) as exc:
        raise ValueError("malformed witness record") from exc


def _unique(pairs):
    result = dict(pairs)
    _require(len(result) == len(pairs), "duplicate JSON key")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    args = parser.parse_args()
    try:
        doc = json.loads(args.file.read_text(encoding="utf-8"), object_pairs_hook=_unique)
        print(json.dumps(check(doc)))
    except (OSError, ValueError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
