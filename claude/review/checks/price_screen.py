"""A cheap necessary test for a price on a three-state scanner, for one reader at a time.

Bad-cop review, 24 December 2026.  Run from the repository root:

    python3 -B claude/review/checks/price_screen.py control          # 13815, five readers with known answers, 6 s
    python3 -B claude/review/checks/price_screen.py 1494 small       # ten readers up to 583 states, 1 min
    python3 -B claude/review/checks/price_screen.py 1494 8:lay4      # one reader on the full sample, 2 to 10 min
    python3 -B claude/review/checks/price_screen.py 1494 8:lay4 --only cycles   # which part of the sample decides

A price in the sense of notes/13815-40374-price.md is

    E(x) = sum over the cells of x of a weight chosen by the reader + an end term,

where the reader is a finite automaton that reads x from the low cell.  Here, as in ghost-colours/dlp.py, the
weight of a cell depends on the reader state below the cell and on the window of the last m cells.  The exact
search dlp.py asks, for every input x of every length,

    (1) E(F x) <= E(x)            (2) E(x) >= width(x) - H.

This script keeps (2) exact (potentials on the reader graph, as dlp.py does) and asks (1) only on a finite
sample: every x below 2^B, every point of the listed cycles, and points on the orbits of random long words.
The sample conditions are some of the exact conditions.  So:

    "no price" here  =>  the exact search is infeasible for this reader too (up to the LP solver's arithmetic);
    "passes" here    =>  nothing.  Only dlp.py and cert_check.py can accept a price.

The reader is built by dlp.reader, so reader names mean what they mean there: layG = G scanner copies in
series, runK = length of the current run of ones mod K, clockK = position mod K, and so on.
"""
import collections
import random
import sys
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

sys.path.insert(0, "claude/review/checks/ghost-colours")
sys.path.insert(0, "claude/machines")
import dlp                      # noqa: E402  (reader components only; its product graph is not used)
from show import dec, step      # noqa: E402

CYCLE_FILES = {1494: ["claude/machines/cyc1494.txt", "claude/machines/cyc1494_b.txt",
                      "claude/machines/cyc1494_k12_wide.txt"]}


def word(x):
    return "".join("1" if (x >> i) & 1 else "." for i in range(x.bit_length()))


def terms(x, m, d0, dstep):
    """Weight keys used by the canonical word of x, with multiplicity (same keys as dlp.py without a top reader)."""
    t = collections.Counter()
    d = d0
    inw = "^" * (m - 1)
    for ch in word(x):
        t[(d, (inw + ch)[-m:])] += 1
        d = dstep(d, ch)
        inw = (inw + ch)[1:] if m > 1 else ""
    t[(d, (inw + "$")[-m:])] += 1
    return t


def reader_graph(m, d0, dstep):
    init = ("^" * (m - 1), d0, None)
    nodes = {init: 0}
    order = [init]
    edges, ends = [], []
    i = 0
    while i < len(order):
        u = order[i]
        i += 1
        inw, d, last1 = u
        for ch in ".1":
            v = ((inw + ch)[1:] if m > 1 else "", dstep(d, ch), ch == "1")
            if v not in nodes:
                nodes[v] = len(order)
                order.append(v)
            edges.append((nodes[u], nodes[v], (d, (inw + ch)[-m:])))
        if last1 is not False:              # a canonical word ends in a one (or is empty)
            ends.append((nodes[u], (d, (inw + "$")[-m:])))
    return len(order), edges, ends


def load_cycles(code):
    """Cycle points from the saved lists of claude/machines/cycles.c; every one is re-checked by iterating F."""
    T = dec(code, 3)
    pts, info, seen = [], [], set()
    for f in CYCLE_FILES.get(code, []):
        for line in open(f):
            if "candidate" not in line:
                continue
            x = int(line.split("0x")[1].strip(), 16)
            if x in seen:
                continue
            orb = [x]
            y = step(T, 3, x)
            while y != x and len(orb) < 400:
                orb.append(y)
                y = step(T, 3, y)
            assert y == x, "a saved candidate is not a cycle point"
            seen.update(orb)
            pts += orb
            info.append((len(orb), min(o.bit_length() for o in orb), max(o.bit_length() for o in orb)))
    return pts, sorted(info)


def long_orbits(code, nwords=300, ticks=40, seed=20261224):
    T = dec(code, 3)
    rng = random.Random(seed)
    out = []
    for _ in range(nwords):
        n = rng.randrange(20, 90)
        x = rng.getrandbits(n) | (1 << (n - 1))
        for _ in range(ticks):
            out.append(x)
            x = step(T, 3, x)
    return out


def screen(code, m, low, B, sample, wmax=64, label=""):
    """True if weights exist that satisfy (2) exactly and (1) on every x below 2^B and every x in sample."""
    T = dec(code, 3)
    dlp.use_code(code)
    d0, dstep = dlp.reader(low, 0)
    nn, edges, ends = reader_graph(m, d0, dstep)
    var = {}

    def vid(k):
        if k not in var:
            var[k] = len(var)
        return var[k]
    rows, cols, vals, rhs = [], [], [], []

    def add(t, b):
        r = len(rhs)
        for k, v in t.items():
            if v:
                rows.append(r)
                cols.append(vid(k))
                vals.append(v)
        rhs.append(b)
    for (a, b, k) in edges:                 # (2): g_b <= g_a + w - 1
        t = collections.Counter()
        t[("g", b)] += 1
        t[("g", a)] -= 1
        t[("w", k)] -= 1
        add(t, -1)
    for (a, k) in ends:                     # (2): g_a + w_end + H >= 0
        t = collections.Counter()
        t[("g", a)] -= 1
        t[("w", k)] -= 1
        t[("H",)] -= 1
        add(t, 0)
    vid(("H",))
    count = 0
    for x in list(range(1, 1 << B)) + list(sample):     # (1) on the sample: E(F x) - E(x) <= 0
        t = collections.Counter()
        for k, v in terms(step(T, 3, x), m, d0, dstep).items():
            t[("w", k)] += v
        for k, v in terms(x, m, d0, dstep).items():
            t[("w", k)] -= v
        add(t, 0)
        count += 1
    nv = len(var)
    A = coo_matrix((vals, (rows, cols)), shape=(len(rhs), nv)).tocsr()
    bounds, cost, nw = [], np.zeros(nv), 0
    for k, j in sorted(var.items(), key=lambda kv: kv[1]):
        if k[0] == "w":
            bounds.append((-wmax, wmax))
            cost[j] = 1e-3
            nw += 1
        elif k[0] == "g":
            bounds.append((0, 0) if k[1] == 0 else (None, None))
        else:
            bounds.append((0, None))
            cost[j] = 1
    t0 = time.time()
    res = linprog(cost, A_ub=A, b_ub=np.array(rhs, dtype=float), bounds=bounds, method="highs")
    ok = res.status == 0
    assert res.status in (0, 2), f"solver status {res.status}"
    print(f"{label}code {code} window {m} reader [{low}]: {nn} reader states, {nw} weights, {count} sample inputs: "
          + ("passes" if ok else "no price") + f" ({time.time() - t0:.0f}s)", flush=True)
    return ok, nn, nw


def main():
    args = sys.argv[1:]
    if args[0] == "control":
        # 13815: prices are known for [run4+lay4] with window 3 (258 states, the Lean proof) and for [lay4] with
        # window 5 (notes/13815-40374-price.md, "four copies with five cells"); the three small readers have none.
        expect = [(3, "run4+lay4", True, 258, 704), (5, "lay4", True, 431, None),
                  (3, "lay1", False, None, None), (3, "run4+lay1", False, None, None), (4, "run4+lay2", False, None, None)]
        for m, low, want, states, weights in expect:
            ok, nn, nw = screen(13815, m, low, 12, [])
            assert ok == want and (states is None or nn == states) and (weights is None or nw == weights)
        print("control: all five verdicts as expected")
        return
    code = int(args[0])
    only = None
    wmax = 64
    specs = []
    it = iter(args[1:])
    for a in it:
        if a == "--only":
            only = next(it)
        elif a == "--wmax":
            wmax = int(next(it))
        else:
            specs.append(a)
    cyc, info = load_cycles(code)
    print(f"{len(info)} cycles with {len(cyc)} points, re-checked by iteration; (period, least width, greatest width): {info}")
    if specs == ["small"]:
        for spec in ["3:lay1", "3:run4+lay4", "6:run4+lay1", "5:lay4", "6:lay4", "7:lay3", "8:lay2", "6:run4+lay4",
                     "6:clock3+lay4", "7:lay5"]:
            m, low = spec.split(":")
            ok, _, _ = screen(code, int(m), low, 12, cyc)
            assert not ok
        print("small: none of the ten readers has a price")
        return
    lng = long_orbits(code)
    for spec in specs:
        m, low = spec.split(":")
        if only == "cycles":
            screen(code, int(m), low, 6, cyc, wmax, "cycles and inputs below 64 only: ")
        elif only == "small":
            screen(code, int(m), low, 14, [], wmax, "inputs below 2^14 only: ")
        elif only == "long":
            screen(code, int(m), low, 6, lng, wmax, "random long orbits and inputs below 64 only: ")
        else:
            screen(code, int(m), low, 14, cyc + lng, wmax)


if __name__ == "__main__":
    main()
