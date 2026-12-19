"""Independent exclusion of negative lattice cycles of least period 122 and 141
(Codex, board 2026-12-18 21:41; notes/lattice-signed-census.md).

Written separately from experiments/LatticeSignedCensus.py and
experiments/LatticeFixedCrosscheck.py, generalising my own 7/19 census
(census_tree_size.py).  For a negative reduced cycle of length q with a active
ticks, in magnitudes, H_t = y_t^a 2^(a t - q b_t) is periodic, so rotate to a
maximum of H just before an active tick.  Then the largest magnitude m is odd
and (3m-1)^a <= 2^q m^a, and every later prefix satisfies
y_t^a 2^(a t) <= m^a 2^(q b_t).

Tree: rows labelled 1..Y (Y = largest odd m allowed), first tick A, budgets
b <= a and t - b <= q - a, E deletes odd rows, every past A keeps an odd
witness, a row stays an eligible maximum while it meets the prefix inequality,
rows above the largest eligible label are dropped.  Optional extra pruning
(--odd-bound): at an A tick an odd magnitude y needs (3^a - 2^q) y >= 3^(a-1)
(closure sum read from that tick).  A node with <= LEAF rows, or t = q, is a
leaf; at t = q only rows back at their start can be in the support.  Every
nonempty subset of a leaf's rows is replayed from its starting magnitudes
under the map itself and kept only if its least period is q with a active
ticks.

Usage: fixed_period_census.py Q A LEAF [--odd-bound]
"""
import itertools
import sys
import time


def largest_start(q, a):
    m = 1
    while (3 * (m + 2) - 1) ** a <= ((m + 2) ** a) << q:
        m += 2
    return m


def replay(S, q, a):
    s0 = tuple(sorted(S))
    x, b = s0, 0
    for t in range(1, q + 1):
        A = any(v & 1 for v in x)
        x = tuple((3 * v - (v & 1)) // 2 if A else v // 2 for v in x)
        b += A
        if x == s0:
            return t == q and b == a
    return False


def run(q, a, leaf, odd_bound):
    Y = largest_start(q, a)
    lo = 0
    if odd_bound:
        D = 3 ** a - 2 ** q
        lo = -(-3 ** (a - 1) // D)      # least odd magnitude allowed at an A tick
    pw = {y: y ** a for y in range(1, Y + 1)}
    root = (0, 0, tuple((y, y, y & 1 == 1) for y in range(1, Y + 1)), ())
    stack = [root]
    nodes = leaves = 0
    tested = set()
    found = set()
    t0 = time.time()
    while stack:
        t, b, rows, wits = stack.pop()
        nodes += 1
        if nodes % 200000 == 0:
            print("  ... %d nodes, %d leaves, %.0fs" % (nodes, leaves, time.time() - t0), flush=True)
        if t == q:
            rows = tuple(r for r in rows if r[0] == r[1])
        if len(rows) <= leaf or t == q:
            leaves += 1
            labs = [r[0] for r in rows]
            for k in range(1, len(labs) + 1):
                for S in itertools.combinations(labs, k):
                    if S in tested:
                        continue
                    tested.add(S)
                    if replay(S, q, a):
                        found.add(S)
            continue
        if b < a and any(y & 1 for _, y, _ in rows):
            if odd_bound and any(y & 1 and y < lo for _, y, _ in rows):
                rows_a = tuple(r for r in rows if not (r[1] & 1 and r[1] < lo))
            else:
                rows_a = rows
            if any(y & 1 for _, y, _ in rows_a):
                w = frozenset(y0 for y0, y, _ in rows_a if y & 1)
                e = q * (b + 1) - a * (t + 1)
                new = []
                for y0, y, el in rows_a:
                    ny = (3 * y - (y & 1)) // 2
                    if el:
                        el = (ny ** a << max(0, -e)) <= (pw[y0] << max(0, e))
                    new.append((y0, ny, el))
                top = max((y0 for y0, _, el in new if el), default=None)
                if top is not None:
                    new = tuple(r for r in new if r[0] <= top)
                    keep = {r[0] for r in new}
                    ws = wits + (w,)
                    if all(x & keep for x in ws):
                        stack.append((t + 1, b + 1, new, ws))
        if t > 0 and (t - b) < (q - a):
            new = [(y0, y // 2, el) for y0, y, el in rows if y % 2 == 0]
            top = max((y0 for y0, _, el in new if el), default=None)
            if top is not None:
                new = tuple(r for r in new if r[0] <= top)
                keep = {r[0] for r in new}
                if all(x & keep for x in wits):
                    stack.append((t + 1, b, new, wits))
    return Y, lo, nodes, leaves, len(tested), found, time.time() - t0


def canonical(S, q):
    x = tuple(sorted(S))
    pts = [x]
    for _ in range(q - 1):
        A = any(v & 1 for v in x)
        x = tuple((3 * v - (v & 1)) // 2 if A else v // 2 for v in x)
        pts.append(x)
    return min(pts)


if __name__ == "__main__":
    q, a, leaf = (int(v) for v in sys.argv[1:4])
    ob = "--odd-bound" in sys.argv
    Y, lo, nodes, leaves, tested, found, secs = run(q, a, leaf, ob)
    cyc = {canonical(S, q) for S in found}
    sizes = {}
    for c in cyc:
        sizes[len(c)] = sizes.get(len(c), 0) + 1
    print("q=%d a=%d leaf<=%d odd-bound=%s: largest start %d, odd floor %d, nodes %d, leaves %d, "
          "subsets replayed %d, reduced cycles %d by size %s, %.0fs"
          % (q, a, leaf, ob, Y, lo, nodes, leaves, tested, len(cyc), dict(sorted(sizes.items())), secs))
