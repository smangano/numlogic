#!/usr/bin/env python3
"""One-step additive window ranks by linear programming.

rank(x) = sum over k-windows of the word 0^(k-1) . bits(x) of weight[w]
          + low[x mod 2^k]            (a bounded term for the low end)
Ask for real weights with rank(F x) <= rank(x) - 1 for all 1 < x < 2^n.
A feasible table is then replayed on all x < 2^n_check.
Maps: T (shortcut 3x+1), U (the paper's one-entry change), M (shortcut 3x-1,
with the cycles through 1, 5 and 17 exempt), Q (shortcut 5x+1, exempt below 2^6).
Usage: python3 -B next_rung_lp.py
"""
import numpy as np
from scipy.optimize import linprog

def machine(x, alt):
    if x % 2 == 0:
        return x // 2
    x >>= 1
    a, out, i = 2, 0, 0
    while x or a:
        b = x & 1
        x >>= 1
        out |= ((a + b) & 1) << i
        i += 1
        if b == 0:
            a = max(a - 1, 0)
        elif a == 0:
            a = 2 if alt else 1
        else:
            a = 2
    return out

MAPS = {
    "T": (lambda x: machine(x, False), lambda x: x <= 2),
    "U": (lambda x: machine(x, True), lambda x: x <= 2),
    "M": (lambda x: (3 * x - 1) // 2 if x & 1 else x // 2, lambda x: x <= 136),
    "Q": (lambda x: (5 * x + 1) // 2 if x & 1 else x // 2, lambda x: x <= 64),
}

def features(x, k):
    f = np.zeros(2 ** k + 2 ** k, dtype=np.int32)
    mask = 2 ** k - 1
    for i in range(x.bit_length()):
        f[(x >> i) & mask] += 1
    f[2 ** k + (x & mask)] += 1
    return f

def solve(name, k, n):
    F, exempt = MAPS[name]
    rows = set()
    for x in range(2, 2 ** n):
        if exempt(x):
            continue
        rows.add(tuple(features(F(x), k) - features(x, k)))
    A = np.array(sorted(rows), dtype=float)
    res = linprog(np.zeros(A.shape[1]), A_ub=A, b_ub=-np.ones(len(A)),
                  bounds=[(-1e4, 1e4)] * A.shape[1], method="highs")
    return res, len(A)

def replay(name, k, w, n):
    F, exempt = MAPS[name]
    worst = -1e9
    for x in range(2, 2 ** n):
        if exempt(x):
            continue
        worst = max(worst, float((features(F(x), k) - features(x, k)) @ w))
    return worst

def main():
    print("map  k  n   distinct rows  one-step rank?  worst change on replay to 2^(n+3)")
    for name in ("U", "T", "M", "Q"):
        for k in (1, 2, 3, 4, 5):
            n = 13
            res, rows = solve(name, k, n)
            if res.status == 0:
                worst = replay(name, k, res.x, n + 3)
                print(f"{name}    {k}  {n}  {rows:6d}  feasible    {worst:+.3f}")
            else:
                print(f"{name}    {k}  {n}  {rows:6d}  infeasible")

if __name__ == "__main__":
    main()
