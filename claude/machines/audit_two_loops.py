"""Check the two-return and high-column theorems, or replay the finite graphs.

Run from the repository root. See notes/switch-two-loops.md.
"""
import argparse
from collections import defaultdict

from audit_alternative import build, require
from audit_compensation import MODULES as DEPS, evaluate
from audit_single import Graph

CHECKS = {
    "Decode": """shift last overlap read aims shape forced solution all_targets expanded
        dictated no_collision suffix""",
    "HighPhase": """Loop.dark Loop.phase Loop.support_iff Loop.bottom_iff Loop.wires
        mixed_requires_spill closed no_lift spill_cycle""",
    "TwoLoops": "target_append forward finite recurrent fork sufficient",
    "Split": """ExactTwo.ne first stepGap initial separate control elapsed_append D_odd
        closedCross cycles pivot endpoint merge""",
    "LoopCode": """spent_append ordinary_append of_fork Pair.swap Pair.valid
        Pair.equal_time Pair.equal_odd Pair.append_code Pair.returns Pair.legal Pair.time
        Pair.odd Pair.concat Pair.interval Pair.start Pair.binary Pair.injective
        Pair.positive Pair.factor Pair.ternary Pair.unit_step Pair.odd_denom
        Pair.constant Pair.defect Pair.cancellation required""",
    "LoopBudget": "stable cheap padding choices near_half",
}
MODULES = [m for m in DEPS if m not in ("AffineExample", "Injection")] + list(CHECKS)
THEOREMS = [f"SmallMachine{module}.{name}" for module, names in CHECKS.items()
            for name in names.split()]


def analyze(path):
    """All length-six walks that pass the entry and every later test."""
    rows = set()
    edges = {}
    with open(path) as stream:
        for line in stream:
            width, start, word, end = line.split()
            k, x, y = int(width), int(start), int(end)
            require(5 <= k <= 57 and len(word) == 6 and set(word) <= set("AB"), line)
            require((k, x, word) not in rows, line)
            rows.add((k, x, word))
            g = Graph(k)
            require(evaluate(k, x, word)[0] == y and g.survives(y), line)
            edge = word[0], (k, g.move(x, int(word[0] == "B")))
            require(edges.setdefault((k, x), edge) == edge, ("two first moves", line))
    require((len(rows), len(edges)) == (3014, 2828), (len(rows), len(edges)))
    print(len(rows), "rows,", len(edges), "starts, each with just one first move.")
    # A path that survives forever must remain in this finite partial function.
    # Conversely, every retained edge is itself a legal passing transition.
    tails = defaultdict(list)
    for start in sorted(edges):
        state = start
        path = {}
        while state in edges and state not in path:
            path[state] = len(path)
            state = edges[state][1]
        if state in path:
            cycle = list(path)[path[state]:]
            tails[min(cycle)].append((start, path[state], len(cycle)))
    sizes = []
    for key in sorted(tails):
        entries = tails[key]
        n = entries[0][2]
        sizes.append(n)
        p = key
        word = ""
        for _ in range(n):
            a, p = edges[p]
            word += a
        require(p == key, key)
        print(key, word, "infinite starts", len(entries), "max transient",
              max(row[1] for row in entries))
    require(sorted(sizes) == [1]*10 + [2] and sum(map(len, tails.values())) == 36, tails)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--passing", metavar="FILE")
    args = parser.parse_args()
    if args.passing:
        if not __debug__:
            raise RuntimeError("Use Python with assertions enabled")
        analyze(args.passing)
    else:
        build(MODULES, THEOREMS, tuple(CHECKS))
