"""Replay the short two-loop test from the 1494 record argument.

Run python3 -B experiments/rigidity1494/short_loops.py from the repo root.
The search follows the existing filter. Check the rejected words again
using the arithmetic scanner with both boundary sets free. Lean does
its own enumeration in SmallMachine1494SymbolicLoopBound.lean.
"""

from collections import Counter
from itertools import combinations, product

from blind15 import DEAD, SIXTEEN, filter_table
from symbolic_cuts import raw_filter


def first_failure(table, a, b):
    """Shortest rejected concatenation of a and b, in whole blocks."""
    todo = [(0, "")]
    seen = {0}
    for q, bits in todo:
        for bit, block in enumerate((a, b)):
            dest = q
            for t in block:
                dest = table[dest][int(t)]
            path = bits + str(bit)
            if dest == DEAD:
                return path
            if dest not in seen:
                todo.append((dest, path))
                seen.add(dest)
    raise AssertionError(f"no rejection by this filter: {a}, {b}")


def main():
    words = ["".join(t) for n in (1, 2) for t in product("0123", repeat=n)]
    table = filter_table(SIXTEEN)
    run = raw_filter(SIXTEEN.depth)
    counts = Counter()
    for u, v in combinations(words, 2):
        a, b = u + v, v + u
        if a == b:
            continue
        bits = first_failure(table, a, b)
        joined = "".join((a, b)[int(bit)] for bit in bits)
        if run(joined)[-1]:
            raise AssertionError(f"arithmetic replay disagreed: {u}, {v}, {bits}")
        counts[len(bits)] += 1
        if len(bits) >= 4:
            print(f"u={u}, v={v}, choices={bits}, rejection={joined}")
    print(f"Pairs by first rejection in the stored filter: {dict(sorted(counts.items()))}")
    if counts != {1: 95, 2: 65, 3: 24, 4: 2}:
        raise AssertionError("unexpected two-loop counts")


if __name__ == "__main__":
    main()
