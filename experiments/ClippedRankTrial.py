"""Fit signed sums clipped at zero on deadline-attaining paths.

Requires z3-solver. CheckTightRanks verifies the rejection witnesses with
standard Python alone.
"""
from collections import Counter
import json

import z3

from CheckCountdownPrefixes import ROOT, SLACK, dec, require, scanner
from CheckTightRanks import orbit


def slowest(tick, slack):
    """Find all tight 17-bit starts. Cache entry times on merged paths."""
    entry = {}
    for seed in range(2**16, 2**17):
        path = []
        x = seed
        while x not in entry and x not in path:
            require(len(path) < 64, f"Unresolved orbit from {seed}")
            path.append(x)
            x = tick(x)
        if x not in entry:
            i = path.index(x)
            for y in path[i:]:
                entry[y] = 0
            path = path[:i]
        for y in reversed(path):
            entry[y] = 1 + entry[x]
            x = y
        require(entry[seed] <= 17 + slack, f"Deadline failed at {seed}")
        if entry[seed] == 17 + slack:
            yield seed


def charges(table, memory, x):
    """A free integer per transition and ending, shared across all words."""
    q, history = 0, ()
    for i in range(x.bit_length()):
        b = (x >> i) & 1
        yield q, history, b
        history = (history + ((q, b),))[-memory:] if memory else ()
        q = table[q, b][0]
    yield q, history, None


def fit(code, tick, memory, starts, expected):
    table = dec(code, 3)
    bounds = {}
    for seed in starts:
        path, entry = orbit(tick, seed)
        for i, x in enumerate(path):
            lo, hi = bounds.get(x, (0, x.bit_length()))
            # A positive lower bound constrains the raw sum. A forced rank
            # of zero allows any nonpositive raw sum, including on cycles.
            remaining = max(0, entry - i)
            bounds[x] = (max(lo, remaining - SLACK[code]),
                         min(hi, max(0, seed.bit_length() - i)) if remaining else 0)

    solver = z3.SolverFor("QF_LIA")
    solver.set(timeout=10000)
    weight, score = {}, {}
    for x, (lo, hi) in bounds.items():
        counts = Counter(charges(table, memory, x))
        for key in counts:
            if key not in weight:
                weight[key] = z3.Int(f"w{len(weight)}")
        score[x] = z3.Sum([n * weight[k] for k, n in counts.items()])
        solver.add(score[x] <= hi)
        if lo > 0:
            solver.add(score[x] >= lo)
    for x in bounds:
        nxt = score[tick(x)]
        solver.add(z3.Or(nxt <= 0, nxt + 1 <= score[x]))

    result = solver.check()
    if result == z3.unknown:
        raise RuntimeError(solver.reason_unknown())
    require(result == expected, f"{code}: expected {expected}, got {result}")
    print(code, memory, len(bounds), len(weight), result)
    if result == z3.sat:
        model = solver.model()
        w = {k: model.eval(v, model_completion=True).as_long() for k, v in weight.items()}
        # Replay the fitted rank directly, without linearizing the clipping.
        def rank(x):
            return max(0, sum(w[k] for k in charges(table, memory, x)))

        for x, (lo, hi) in bounds.items():
            r = rank(x)
            require(lo <= r <= hi, f"Rank outside interval at {x}")
            require(rank(tick(x)) <= max(0, r - 1), f"Descent failed at {x}")


def main():
    catalog = json.loads((ROOT / "results/small-machine-arithmetic.json").read_text())
    records = {r["code"]: r for r in catalog["machines"]}
    print("scanner memory words charges status")
    for code, m, count, starts in [
        (13815, 6, 47, [65552, 16733525]),
        (40374, 5, 29, [81924, 498, 2034, 8178]),
    ]:
        tick = scanner(code, records[code])
        fit(code, tick, m, starts, z3.sat)
        attainers = list(slowest(tick, SLACK[code]))
        require(len(attainers) == count and attainers[0] == starts[0], "Wrong cohort")
        starts = starts + attainers[1:]
        fit(code, tick, m, starts, z3.unsat if code == 40374 else z3.sat)
        if code == 13815:
            fit(code, tick, m, starts + [67065173], z3.unsat)


if __name__ == "__main__":
    main()
