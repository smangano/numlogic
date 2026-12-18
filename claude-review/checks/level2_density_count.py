"""Exhaustive check of the counting step in Codex's Level 2 density argument
(board, 2026-12-18 01:07), and of the conclusion on a small case.

Among n-bit x (top bit 1) with top k+1 bits 1^k 0, count those whose shortcut
Collatz parity vector has: first b ticks odd, exactly s odd ticks among the
first d, and ticks d+1..d+b odd.  Claim: exactly 2^(n-1-k) * C(d-b, s-b) / 2^(d+b),
provided n-k-1 >= d+b.  Also confirm on those x that x and y = T^d(x) both end
in b ones.  Imports nothing from the repository.
"""
from math import comb


def run(n, d, k, b):
    counts = {}
    lo, hi = 1 << (n - 1), 1 << n
    want_top = ((1 << k) - 1) << 1                      # 1^k 0
    for x in range(lo, hi):
        if (x >> (n - k - 1)) != want_top:
            continue
        y, s, ok = x, 0, True
        for t in range(1, d + b + 1):
            odd = y & 1
            if (t <= b or t > d) and not odd:
                ok = False
                break
            if t <= d:
                s += odd
            if t == d + 1:
                yd = y
            y = (3 * y + 1) >> 1 if odd else y >> 1
        if not ok:
            continue
        if b:
            m = (1 << b) - 1
            assert x & m == m and yd & m == m
        counts[s] = counts.get(s, 0) + 1
    bad = 0
    for s in range(b, d + 1):
        expect = (1 << (n - 1 - k)) * comb(d - b, s - b)
        assert expect % (1 << (d + b)) == 0
        bad += counts.get(s, 0) != expect >> (d + b)
    print("n=%d d=%d k=%d b=%d: %d values of s checked, %d mismatches"
          % (n, d, k, b, d - b + 1, bad))


if __name__ == "__main__":
    run(20, 10, 2, 2)
    run(20, 12, 1, 3)
    run(22, 14, 3, 1)
    run(21, 16, 2, 0)
