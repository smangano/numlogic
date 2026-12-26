"""Exact cycle obstruction in notes/1494-cycle-prices.md. Standard library only.

Run python3 -B experiments/SmallMachine1494CyclePrices.py from the repository.
The seed file supplies candidates, not hypotheses about their periods or coverage.
"""
from collections import Counter
from math import gcd
from pathlib import Path
import re

from SmallMachine1494Pairs import TABLE, scan
from SmallMachine1494Prices import send, valid


SEEDS = Path(__file__).resolve().parents[1] / "claude/machines/cyc1494.txt"
START = ("#B", "#C")
KEEP = ("AA", "AB", "AC", "BB", "CB")
ALL = START + KEEP + ("BA", "CA")


def column(x):
    """Complete column, including the final new A. Keep leading As until width."""
    w = "A"
    while x:
        w = send(w, x & 1)
        x >>= 1
    return w.lstrip("A")


def psi(w):
    # Cross-check the letter formula using the integer scanner's transition table.
    bit = 0
    out = []
    for a in w:
        state, bit = TABLE["ABC".index(a)][bit]
        out.append("ABC"[state])
    assert "".join(out) + "A" == send(w)
    return send(w).lstrip("A")


def cycles():
    for period, seed in re.findall(r"period (\d+) candidate (0x[0-9a-f]+)", SEEDS.read_text()):
        p, x = int(period), int(seed, 16)
        if not x:
            continue
        y = x
        checkpoints = []
        for i in range(1, p + 1):
            before = y.bit_length()
            y = scan(0, y) >> 1
            change = y.bit_length() - before
            assert change in (-2, 1)
            if change == -2:
                checkpoints.append(y)
            assert (y == x) == (i == p)
        w = column(x)
        path = {}
        # Verify an actual return of the complete trimmed word. The bound is
        # a guard for replaying these witnesses, not a bound on other orbits.
        while w not in path:
            assert len(path) < 1000 and valid(w) and w.endswith("A")
            path[w] = len(path)
            w = psi(w)
        cycle = tuple(path)[path[w]:]
        assert len(cycle) == p and psi(cycle[-1]) == cycle[0]
        yield cycle, checkpoints


def features(w, reduced, quadratic):
    counts, pairs = Counter(), Counter()
    for a, b in zip("#" + w, w):
        label = a + b
        assert label in ALL
        if quadratic:
            for old, n in counts.items():
                pairs[old, label] += n
        counts[label] += 1

    if reduced:
        if quadratic:
            block = [counts[e] for e in START]
            block += [pairs[e, f] for e in START + KEEP for f in KEEP]
        else:
            block = [counts[e] for e in START + KEEP]
    else:
        block = [1] + [counts[e] for e in ALL]
        if quadratic:
            block += [pairs[e, f] for e in ALL for f in ALL]
    zeros = [0] * len(block)
    return block + zeros if w.rstrip("A")[-1] == "B" else zeros + block


def rank(rows):
    """Rational rank by integer row operations with exact content removal."""
    basis = {}
    for row in rows:
        for i, pivot in basis.items():
            if row[i]:
                row = [pivot[i] * a - row[i] * b for a, b in zip(row, pivot)]
                content = gcd(*row)
                if content > 1:
                    row = [a // content for a in row]
        if any(row):
            i = next(j for j, a in enumerate(row) if a)
            basis[i] = row
    return len(basis)


def check_words(rings):
    assert Counter(map(len, rings)) == {3: 2, 12: 14, 18: 2}
    words = [w for ring in rings for w in ring]
    assert len(set(words)) == len(words) == 210
    print("Verified 18 disjoint column cycles and 210 returning words.")
    for quadratic, name, expected in [(False, "additive", 13), (True, "pairs", 73)]:
        for reduced in [False, True]:
            values = {w: features(w, reduced, quadratic) for w in words}
            rows = [[a - b for a, b in zip(values[w], values[psi(w)])] for w in words]
            size = len(rows[0])
            r = rank(rows)
            assert r == expected
            if reduced:
                assert size == r + 1
                # Each selector block starts with two start indicators.
                assert all(v[0] + v[1] + v[size//2] + v[size//2+1] == 1
                           for v in values.values())
            print(name, "reduced" if reduced else "full", "coordinates", size, "rank", r)


def block(x):
    """Number of gains, then the row immediately after the next shrink."""
    for r in range(4):
        y = scan(0, x) >> 1
        if y.bit_length() == x.bit_length() - 2:
            return r, y
        assert y.bit_length() == x.bit_length() + 1
        x = y
    raise AssertionError("four gains")


# State and preceding bit. The start marker has its own outgoing edges.
VERTICES = ((0, None), (0, 0), (0, 1), (1, 1), (2, 0))


def row_features(x):
    r, _ = block(x)
    q, prev = 0, None
    counts = Counter()
    while x:
        bit = x & 1
        assert (q, prev) in VERTICES
        counts[q, prev, bit] += 1
        q, prev = TABLE[q][bit][0], bit
        x >>= 1
    assert (q, prev) == (int(r != 0), 1)
    v = [1] + [counts[s, b, a] for s, b in VERTICES for a in (0, 1)]
    return [value if r == i else 0 for i in range(4) for value in v]


def check_checkpoints(rings):
    rows = []
    branches = set()
    for ring in rings:
        for x, y in zip(ring, ring[1:] + ring[:1]):
            r, after = block(x)
            assert after == y
            branches.add(r)
            rows.append([a - b for a, b in zip(row_features(x), row_features(y))])
    assert branches == {0, 2, 3} and len(rows) == 70
    assert len(rows[0]) == 44 and rank(rows) == 20
    # Padding the little witness by a further low zero adds one edge.
    assert scan(0, 10) == 6 and scan(0, 3) == 1
    padding = [a - b for a, b in zip(row_features(12), row_features(6))]
    assert padding == [0, 0, 0, 1] + [0] * 40
    assert rank(rows + [padding]) == 20
    print("70 checkpoint comparisons on branches 0, 2, 3: rank 20, also with 12 - 6.")

    # An r=1 checkpoint between two checkpoints that already have equal
    # prices must share that price. Check seven such short paths directly.
    for x in [196, 360, 492, 652, 680, 1288, 1308]:
        a, y = block(x)
        b, z = block(y)
        c, t = block(z)
        assert (a, b, c) == (0, 0, 1) and t and block(t)[0] in branches
        rows.append([i - j for i, j in zip(row_features(y), row_features(z))])
    assert rank(rows) == 27
    print("With seven intermediate branch-1 checkpoints: rank 27 across all four branches.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for this check.")
    words, checkpoints = zip(*cycles())
    check_words(words)
    check_checkpoints(checkpoints)
