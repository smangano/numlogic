"""A weighted window count for 315, compared several ticks apart (sampled search).

Phi(x) = sum over all bit positions i of w(the k bits of x starting at i), with w(0..0) = 0
and w >= 1 on every other window.  On words whose longest zero run is at most 8 and with
k >= 9 every window that starts at or below the top bit is nonzero, so Phi(x) >= width(x).
If Phi(F^n(x)) <= Phi(x) held on the whole class {x in S_2 : zero runs <= 8}, which every
orbit enters and never leaves (board 2026-12-20 22:29 UTC), every orbit would be bounded.

This file only SAMPLES that inequality: it collects the linear constraints given by real
orbit segments and asks a linear program for weights between 1 and 10,000.  "Infeasible"
refutes the pair (k, n) for weights in that range, because every constraint comes from a
real orbit.  "Feasible" is evidence only; an exact check over all words is a separate
computation.

Run:  python claude/review/checks/window_count_315.py K GAP      (needs numpy and scipy)
      for example  9 6  (infeasible),  11 6  and  9 12  (feasible)
"""
import os
import random
import sys
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cycles_315 import F, Z


def counts(x, k):
    c, mask = {}, (1 << k) - 1
    while x:
        v = x & mask
        c[v] = c.get(v, 0) + 1
        x >>= 1
    return c


def starts(nrandom=300, maxblock=10, seed=42):
    rng = random.Random(seed)
    out = []
    for _ in range(nrandom):
        n = rng.randrange(24, 160)
        out.append(rng.getrandbits(n) | 1 << (n - 1))
    for ln in range(1, maxblock + 1):                 # every periodic word with a short block
        for b in range(1, 1 << ln):
            x = 0
            while x.bit_length() < 70:
                x = (x << ln) | b
            out.append(x)
            out.append((x << 7) | rng.getrandbits(7))
    for n in range(2, 40):                            # the families on the board
        out += [int("20" * n, 4), int("120" * n, 4), (4**n - 1) // 3, 2 * (4**n - 1) // 3, 4**n - 1,
                1 << (2 * n), int("012" * n + "21" * 5, 4)]
    for L in (5, 9, 15, 25):                          # Codex's moving block (PR 23 note), tick 0
        for m in (1, 2, 3):
            for r in (4, 7):
                N = L + 6 * m + r
                a = ("21" * N)[:N]
                out.append(int(a[:L] + "012" * (2 * m) + a[L + 6 * m:], 4))
    return out


def constraints(k, gap, xs, horizon=600):
    """Distinct rows  counts(F^gap(y)) - counts(y)  over orbit points y in S_8 with zero runs <= 8."""
    seen, rows, cols, vals = set(), [], [], []
    for x in xs:
        for _ in range(8):
            x = F(x)
        while Z(x) > 8:
            x = F(x)
        orb = [x]
        while len(orb) < horizon:
            y = F(orb[-1])
            if len(orb) >= 2 and y == orb[-2]:        # reached a two-cycle: keep one full comparison
                orb.extend([y, orb[-1]] * (gap // 2 + 1))
                break
            orb.append(y)
        cs = [counts(v, k) for v in orb]
        for i in range(len(orb) - gap):
            d = dict(cs[i + gap])
            for v, a in cs[i].items():
                d[v] = d.get(v, 0) - a
            key = tuple(sorted((v, a) for v, a in d.items() if a and v))
            if key and key not in seen:
                for v, a in key:
                    rows.append(len(seen))
                    cols.append(v)
                    vals.append(a)
                seen.add(key)
    return csr_matrix((vals, (rows, cols)), shape=(len(seen), 1 << k))


def solve(A, k, wmax=10000):
    K = 1 << k
    return linprog(np.ones(K), A_ub=A, b_ub=np.zeros(A.shape[0]), bounds=[(0, 0)] + [(1, wmax)] * (K - 1), method="highs")


def main():
    k, gap = int(sys.argv[1]), int(sys.argv[2])
    t0 = time.time()
    xs = starts()
    A = constraints(k, gap, xs)
    res = solve(A, k)
    verdict = ("feasible on the sample, largest weight %.1f, %d weights above 1" % (res.x.max(), int((res.x > 1 + 1e-9).sum()))
               if res.status == 0 else "INFEASIBLE: no weights between 1 and 10,000 exist" if res.status == 2 else "solver status %d" % res.status)
    print("%d-bit windows, %d ticks apart: %d starts, %d distinct comparisons: %s (%.0fs)"
          % (k, gap, len(xs), A.shape[0], verdict, time.time() - t0), flush=True)


if __name__ == "__main__":
    main()
