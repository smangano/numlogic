#!/usr/bin/env python3
"""Waiting times of additive window ranks on seeds that shadow a rational
cycle.  rank(x) = sum of weight[w] over the k-windows w of the binary word
of x.  wait(x) = least d >= 1 with rank(F^d x) < rank(x).
Seeds: x = H 2^V + (xi mod 2^V) for the elements xi of one rational cycle.
Usage: python3 -B next_rung_waits.py
"""
import random
from fractions import Fraction

def F(x, m=3, c=1):
    return (m * x + c) // 2 if x & 1 else x // 2

def rank(x, k, w):
    s, mask = 0, (1 << k) - 1
    n = x.bit_length()
    for i in range(max(n - k + 1, 1)):
        s += w[(x >> i) & mask]
    return s

def wait(x, k, w, limit, m=3, c=1):
    r0, y = rank(x, k, w), x
    for d in range(1, limit + 1):
        y = F(y, m, c)
        if y < 2 ** 12:
            return d  # fell out of the tested range: counts as success
        if rank(y, k, w) < r0:
            return d
    return limit + 1

def residues(n, d, V):
    return (n * pow(d, -1, 2 ** V)) % 2 ** V

def cycle(n, d, P, m=3, c=1):
    out = []
    for _ in range(P):
        out.append((n, d))
        n = (m * n + c * d) // 2 if n & 1 else n // 2
    return out

def main():
    random.seed(1)
    elems = cycle(-4118, 1931, 8)
    tables = [("popcount", 1, [0, 1]), ("zeros 1, ones 4", 1, [1, 4]),
              ("zeros 2, ones 3", 1, [2, 3])]
    for i in range(5):
        k = 3
        tables.append((f"random width-3 table {i}", k, [random.randint(0, 9) for _ in range(2 ** k)]))
    Vs = [40, 80, 160, 320]
    print("rank".ljust(26), *(f"V={V}".rjust(7) for V in Vs))
    for name, k, w in tables:
        row = []
        for V in Vs:
            best = 0
            for (n, d) in elems:
                for H in range(2 ** 9, 2 ** 9 + 24):
                    x = H * 2 ** V + residues(n, d, V)
                    best = max(best, wait(x, k, w, V))
            row.append(best)
        print(name.ljust(26), *(str(b).rjust(7) for b in row))
    # brute force for comparison: longest wait over all x below 2^n
    print("\nlongest wait over all 2^12 < x < 2^n, brute force")
    print("rank".ljust(26), *(f"n={n}".rjust(7) for n in (14, 16, 18)))
    for name, k, w in tables[:5]:
        row = []
        for n in (14, 16, 18):
            row.append(max(wait(x, k, w, 400) for x in range(2 ** 12 + 1, 2 ** n)))
        print(name.ljust(26), *(str(b).rjust(7) for b in row))

if __name__ == "__main__":
    main()
