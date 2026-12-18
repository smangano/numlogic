#!/usr/bin/env python3
"""Brute-force check of the record bound used when "almost all" arguments are iterated.

Write i for the number of odd shortcuts among the first t and m = 3^i / 2^t.
Call t a record of z when m is no larger than at any earlier time. Then

    0 <= T^t(z) - m z <= i / 2.

So for fixed (t, i) at most i/(2m) + 1 record inputs share a value, and when
m <= 1 the values are spread over an interval: no set of residues modulo 2^w
of small density can receive most of them. This is the elementary reason the
uniform measure can be pushed through several blocks at the cost of factors
polynomial in t (Inselmann, arXiv:2402.03276). When the free bits sit above a
prescribed low word the slope exceeds one and that argument stops; that is
where notes/continuation.md uses the Subspace Theorem.

Usage: record_multiplicity.py ELL T W
  every z below 2^ELL, time T, residues modulo 2^W.   Example: 16 32 5
"""
import sys
from collections import Counter, defaultdict
from fractions import Fraction

L3 = 1.5849625007211562


def main():
    ell, t, w = (int(v) for v in sys.argv[1:4])
    worst = 0.0
    values = defaultdict(Counter)
    residues = Counter()
    records = 0
    for z in range(1 << ell):
        x, i, best = z, 0, 0.0
        for j in range(t):
            if x & 1:
                x = (3 * x + 1) >> 1
                i += 1
            else:
                x >>= 1
            if j + 1 < t:
                best = min(best, i * L3 - (j + 1))
        if i * L3 - t <= best + 1e-12:
            records += 1
            error = x - Fraction(3 ** i * z, 2 ** t)
            assert 0 <= error <= Fraction(i, 2), (z, i, error)
            worst = max(worst, float(error))
            values[i][x] += 1
            residues[x % (1 << w)] += 1
    print(f"inputs below 2^{ell}, time {t}: {records} records; largest T^t(z) - m z = {worst:.3f} (bound {t / 2})")
    print("  i   inputs  distinct values  most inputs on one value  bound i/(2m)+1")
    for i in sorted(values):
        c = values[i]
        if sum(c.values()) * 2000 < (1 << ell):
            continue
        bound = i * 2.0 ** t / (2 * 3.0 ** i) + 1
        print(f"{i:3d} {sum(c.values()):8d} {len(c):16d} {max(c.values()):25d} {bound:15.1f}")
    share = records / (1 << w)
    top = max(residues.values())
    low = min(residues.get(r, 0) for r in range(1 << w))
    print(f"T^t(z) mod 2^{w} over records: largest class {top}, smallest {low}, equal share {share:.1f}")


if __name__ == "__main__":
    main()
