"""Compile the fixed two-tick credit certificate and check eleven equalities.

Add --direct to replay the 32-bit controls with the scalar recurrence.
"""
import argparse
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
import sys

from audit_families import require
from audit_17169 import rule
from cost import certificate, feed, scan
from show import dec

T = dec(17169, 3)
B = range(2)
SMALL = (0, 15, 27, 30, 54, 60, 108)


def start(r):
    s, _ = feed(T, (0,), r % 2)
    return feed(T, s+(0,), r // 2)[0]


def advance(x, b):
    _, _, _, _, w, first, _ = RULE
    v = 2*x+b
    return min(v, 16+v%16), w[v%16] + (first[v%16] if 16 <= v < 32 else 0)


def cost(x, n):
    total = 0
    while n:
        n, b = divmod(n, 2)
        x, price = advance(x, b)
        total += price
    return total + RULE[-1][x%16]


RULE, ROOT, BAD, CREDIT = certificate(rule())
BAD = set(map(tuple, BAD))


def tight():
    """Keep paths with exact initial credit, transitions and last-bit charge."""
    init = defaultdict(set)
    for prefix in range(16):
        a, b, x, r, total = start(prefix % 4), (), ROOT, 0, 0
        for i in B:
            a, y = feed(T, a, prefix >> (2+i) & 1)
            r += y << i
            x, inc = advance(x, y)
            total += inc
            b, _ = feed(T, b+(0,), y)
        p = a, b, x, ROOT, 0
        if CREDIT[p] == total:
            init[r].add(p)
    edges, final = defaultdict(set), set()
    for p, v in CREDIT.items():
        a, b, x, z, _ = p
        for d in B:
            aa, y = feed(T, a, d)
            bb, t = feed(T, b, y)
            xx, inc = advance(x, y)
            zz, spent = advance(z, t)
            q = aa, bb, xx, zz, 0
            if CREDIT[q] + spent == v + inc:
                edges[p, y].add(q)
            if y and aa not in BAD and cost(z, scan(T, b, 1)) == cost(x, 1)+v:
                final.add(p)
    return init, edges, final


def build(initial, children):
    states = [initial]
    ids = {initial: 0}
    out = []
    for s in states:
        x, y, ok = children(s)
        for t in (x, y):
            if t not in ids:
                ids[t] = len(states)
                states.append(t)
        out.append((ids[x], ids[y], ok))
    return states, out


def classify(rows):
    ids = {}
    result = [ids.setdefault(s, len(ids)) for s in rows]
    return result, list(ids)


def minimize(d):
    cls, reps = classify(z for _, _, z in d)
    while True:
        old = len(reps)
        cls, reps = classify((cls[x], cls[y], z) for x, y, z in d)
        if old == len(reps):
            require(all(d[x][2] == z for x, _, z in d), "Padding changed acceptance")
            return reps


def equality():
    """Track all possible credit nodes and acceptance at the last one bit."""
    init, edges, final = tight()

    def children(s):
        if type(s) is int:
            if s == 0:
                return 1, 2, True
            r = s-1
            # Among words shorter than three bits, only zero qualifies.
            return (frozenset(init[r]), r == 0), (frozenset(init[r+2]), False), r == 0
        group, ok = s

        def move(b):
            nxt = frozenset(q for p in group for q in edges[p, b])
            return nxt, (not group.isdisjoint(final) if b else ok)
        return move(0), move(1), ok

    return minimize(build(0, children)[1])


def read(d, q, x):
    while x:
        x, b = divmod(x, 2)
        q = d[q][b]
    return d[q][2]


def after2(d, r):
    return d[d[0][r % 2]][r // 2]


def backward(e, d):
    """Accept y if e accepts y and d accepts F²(y), including the flush."""
    def children(s):
        if type(s) is int:
            if s == 0:
                return 1, 2, e[0][2] and d[0][2]
            r = s-1
            return ((after2(e, r), start(r), 0), (after2(e, r+2), start(r+2), 0),
                    read(e, 0, r) and read(d, 0, scan(T, start(r), 0)))

        i, u, j = s

        def move(b):
            v, t = feed(T, u, b)
            return e[i][b], v, d[j][t]

        return move(0), move(1), e[i][2] and read(d, j, scan(T, u, 0))

    _, rows = build(0, children)
    return minimize(rows), len(rows)


def count(d, n):
    counts = [int(ok) for _, _, ok in d]
    for _ in range(n):
        counts = [counts[i]+counts[j] for i, j, _ in d]
    return counts[0]


def check_final(d):
    """Compare the entire language with a finite list by matching residuals."""
    def children(s):
        return (frozenset(a//2 for a in s if a%2 == 0),
                frozenset(a//2 for a in s if a%2 == 1), 0 in s)

    _, target = build(frozenset(SMALL), children)
    require(d == minimize(target), "Final reader differs from the seven-word language")


def direct_sample():
    """Independent scalar control for y < 2^32 in F²(N), using F(N) = 3D."""
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "review" / "checks"))
    import score_17169_check as ctrl

    ctrl.F = lru_cache(maxsize=262144)(ctrl.F)
    # F shortens by at most two bits. Split D at 17 bits for bounded memory.
    half = ctrl.fibbinary(17)
    sample = set()
    for high in half:
        for low in half:
            if high & 1 and low >> 16:
                continue
            y = ctrl.F(3 * (high << 17 | low))
            if y < 2**32:
                sample.add(y)
    require(len(sample) == 190457, "Unexpected second image")
    return ctrl, {y: y for y in sample}


def replay(direct=False):
    e = d = equality()
    if direct:
        ctrl, sample = direct_sample()
    controls = [51420, 23315, 15401, 10799, 7365, 4376, 2636, 1363, 343, 139, 7]
    print("comparisons  product  minimized  count below 2^32")
    for m, expected in enumerate(controls, 1):
        raw = "-"
        if m > 1:
            d, raw = backward(e, d)
        n = count(d, 32)
        print(f"{m:11} {raw:>8} {len(d):10} {n:17}", flush=True)
        require(expected == n, f"Control mismatch at comparison {m}")
        if direct:
            sample = {y: z for y, x in sample.items()
                      if ctrl.P(z := ctrl.F(ctrl.F(x))) == ctrl.P(x)}
            require(len(sample) == n and all(read(d, 0, y) for y in sample),
                    f"Direct set differs at comparison {m}")
    check_final(d)
    print("All widths:", *SMALL)
    return d


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--direct", action="store_true", help="also check all 32-bit controls")
    replay(parser.parse_args().direct)
