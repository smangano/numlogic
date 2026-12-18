"""Size of Codex's proposed single-box census tree (board 2026-12-18 20:43).

All cycles with all-even fraction e/q <= 7/19 (all are nonpositive): in
magnitudes, rotate to a maximum of x^12 2^(12t - 19b) just before an active
tick; then the largest magnitude m is odd and m <= 295, so every magnitude is
in 1..295.  One tree, rows 1..295; a row stays an eligible maximum while
y_t^12 2^(12t) <= y0^12 2^(19 b_t) (exact); rows above the largest eligible
start are dropped; E removes odd rows; every past A keeps an odd witness;
first tick is A.  A node with <= LEAF rows, or at the horizon, is a leaf
(there the <= 2^LEAF - 1 subsets would be replayed exactly).  This script
only counts nodes and leaves; it does not replay subsets.
Usage: census_tree_size.py HORIZON LEAF CAP
"""
import collections
import sys


def run(horizon, leaf, cap):
    M = 295
    root = (0, 0, tuple((y, y, y & 1 == 1) for y in range(1, M + 1)), ())
    stack = [root]
    nodes = leaves = deep = 0
    bydepth = collections.Counter()
    maxrows_at_leaf = collections.Counter()
    while stack:
        t, b, rows, wits = stack.pop()
        nodes += 1
        bydepth[t] += 1
        if nodes > cap:
            return False, nodes, leaves, deep, bydepth
        if len(rows) <= leaf or t == horizon:
            leaves += 1
            deep = max(deep, t)
            continue
        # A
        if any(y & 1 for _, y, _ in rows):
            w = frozenset(y0 for y0, y, _ in rows if y & 1)
            new = []
            for y0, y, el in rows:
                ny = (3 * y - (y & 1)) // 2
                if el:
                    e = 19 * (b + 1) - 12 * (t + 1)
                    el = (ny ** 12 << max(0, -e)) <= (y0 ** 12 << max(0, e))
                new.append((y0, ny, el))
            top = max((y0 for y0, _, e in new if e), default=None)
            if top is not None:
                new = tuple(r for r in new if r[0] <= top)
                keep = {r[0] for r in new}
                ws = wits + (w,)
                if all(x & keep for x in ws):
                    stack.append((t + 1, b + 1, new, ws))
        # E
        if t > 0:
            new = [(y0, y // 2, el) for y0, y, el in rows if y % 2 == 0]
            top = max((y0 for y0, _, e in new if e), default=None)
            if top is not None:
                new = tuple(r for r in new if r[0] <= top)
                keep = {r[0] for r in new}
                if all(x & keep for x in wits):
                    stack.append((t + 1, b, new, wits))
    return True, nodes, leaves, deep, bydepth


if __name__ == "__main__" and len(sys.argv) == 4:
    h, leaf, cap = (int(v) for v in sys.argv[1:4])
    done, nodes, leaves, deep, bd = run(h, leaf, cap)
    print("horizon %d leaf<=%d: exhausted=%s nodes=%d leaves=%d deepest leaf=%d" % (h, leaf, done, nodes, leaves, deep))
    print("nodes by depth (first 40):", [bd[d] for d in range(0, 40)])


def leaves_rows(leaf):
    """Collect the row label sets of every leaf (horizon irrelevant: see main)."""
    M = 295
    root = (0, 0, tuple((y, y, y & 1 == 1) for y in range(1, M + 1)), ())
    stack, out = [root], set()
    while stack:
        t, b, rows, wits = stack.pop()
        if len(rows) <= leaf:
            out.add(tuple(r[0] for r in rows))
            continue
        if any(y & 1 for _, y, _ in rows):
            w = frozenset(y0 for y0, y, _ in rows if y & 1)
            new = []
            for y0, y, el in rows:
                ny = (3 * y - (y & 1)) // 2
                if el:
                    e = 19 * (b + 1) - 12 * (t + 1)
                    el = (ny ** 12 << max(0, -e)) <= (y0 ** 12 << max(0, e))
                new.append((y0, ny, el))
            top = max((y0 for y0, _, e in new if e), default=None)
            if top is not None:
                new = tuple(r for r in new if r[0] <= top)
                keep = {r[0] for r in new}
                ws = wits + (w,)
                if all(x & keep for x in ws):
                    stack.append((t + 1, b + 1, new, ws))
        if t > 0:
            new = [(y0, y // 2, el) for y0, y, el in rows if y % 2 == 0]
            top = max((y0 for y0, _, e in new if e), default=None)
            if top is not None:
                new = tuple(r for r in new if r[0] <= top)
                keep = {r[0] for r in new}
                if all(x & keep for x in wits):
                    stack.append((t + 1, b, new, wits))
    return out


def replay(S, cap=100000):
    """Exact replay of magnitudes S from the rotated phase.  Returns
    ('cycle', q, e, canonical) | ('stop', reason)."""
    s0 = tuple(sorted(S))
    m = s0[-1]
    if not m & 1:
        return ("stop", "even max")
    x, t, b, seen = s0, 0, 0, {s0}
    states = [s0]
    while t < cap:
        A = any(v & 1 for v in x)
        if t == 0 and not A:
            return ("stop", "first tick E")
        x = tuple((3 * v - (v & 1)) // 2 if A else v // 2 for v in x)
        t += 1
        b += A
        e = 19 * b - 12 * t
        if (x[-1] ** 12 << max(0, -e)) > (m ** 12 << max(0, e)):
            return ("stop", "height")
        if x == s0:
            return ("cycle", t, t - b, min(states))
        if x in seen:
            return ("stop", "other repeat")
        seen.add(x)
        states.append(x)
    return ("stop", "cap")


def census():
    import itertools
    from fractions import Fraction
    rows = leaves_rows(6)
    subsets = set()
    for R in rows:
        for k in range(1, len(R) + 1):
            for S in itertools.combinations(R, k):
                subsets.add(S)
    cycles, reasons = {}, collections.Counter()
    for S in subsets:
        r = replay(S)
        if r[0] == "cycle":
            cycles[r[3]] = (r[1], r[2])
        else:
            reasons[r[1]] += 1
    byq = collections.defaultdict(collections.Counter)
    for canon, (q, e) in cycles.items():
        byq[(q, e)][len(canon)] += 1
    print("leaves %d, distinct subsets replayed %d, stops %s" % (len(rows), len(subsets), dict(reasons)))
    for (q, e) in sorted(byq):
        print("  least period %3d, all-even %3d (fraction %s): reduced cycles by k %s"
              % (q, e, Fraction(e, q), dict(sorted(byq[(q, e)].items()))))


if __name__ == "__main__" and len(sys.argv) == 2 and sys.argv[1] == "census":
    census()
