#!/usr/bin/env python3
"""Rational cycles of x -> (m x + c)/2 (odd), x/2 (even) whose binary digits
are close to uniform: certificates against additive window ranks with a
bounded wait.  See MESSAGE_BOARD.md, Claude (next-rung thread), 2026-12-17.

Usage: python3 -B next_rung_cycles.py [m] [c] [maxP] [maxK]
For each window width k it prints the best cycle element found: one whose
periodic 2-adic digits have every k-window at frequency below
(a/P) log2(m) / 2^k, where the cycle has P ticks of which a are odd.
"""
import sys
from math import gcd, log2

def lyndon(n):
    """Binary Lyndon words of length exactly n (Duval)."""
    w = [-1]
    while w:
        w[-1] += 1
        if len(w) == n:
            yield tuple(w)
        m = len(w)
        while len(w) < n:
            w.append(w[len(w) - m])
        while w and w[-1] == 1:
            w.pop()

def cycle_point(v, m, c):
    """The rational x with parity word v under F and F^P(x) = x."""
    P, a = len(v), sum(v)
    num, j = 0, 0
    for i, bit in enumerate(v):
        if bit:
            num += c * m ** (a - 1 - j) * 2 ** i
            j += 1
    den = 2 ** P - m ** a
    if den < 0:
        num, den = -num, -den
    g = gcd(num, den)
    return num // g, den // g

def step(n, d, m, c):
    return ((m * n + c * d) // 2, d) if n & 1 else (n // 2, d)

def periodic_digits(n, d, cap):
    """Periodic part of the 2-adic digits of n/d (d odd), or None if too long."""
    seen, digits = {}, []
    while n not in seen:
        if len(digits) > cap:
            return None
        seen[n] = len(digits)
        b = n & 1
        digits.append(b)
        n = (n - b * d) // 2
    return digits[seen[n]:]

def max_ratio(per, k):
    L = len(per)
    ext = per + per[:k - 1]
    cnt = {}
    val = 0
    mask = (1 << k) - 1
    for i, b in enumerate(ext):
        val = ((val << 1) | b) & mask
        if i >= k - 1:
            cnt[val] = cnt.get(val, 0) + 1
    return max(cnt.values()) * 2 ** k / L

def main():
    m = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    c = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    maxP = int(sys.argv[3]) if len(sys.argv) > 3 else 14
    maxK = int(sys.argv[4]) if len(sys.argv) > 4 else 8
    cap = 3000000
    best = {}
    for P in range(1, maxP + 1):
        for v in lyndon(P):
            a = sum(v)
            if m ** a <= 2 ** P:
                continue
            bound = a / P * log2(m)
            n, d = cycle_point(v, m, c)
            # check the cycle and visit every element
            x = (n, d)
            for bit in v:
                assert (x[0] & 1) == bit
                x = step(x[0], x[1], m, c)
            assert x == (n, d)
            done = set()
            x = (n, d)
            for _ in v:
                per = periodic_digits(x[0], x[1], cap)
                if per is not None and len(per) >= 2:
                    for k in range(1, maxK + 1):
                        if len(per) < 2 ** k:
                            break
                        r = max_ratio(per, k) / bound
                        if k not in best or r < best[k][0]:
                            best[k] = (r, v, x, len(per), bound)
                x = step(x[0], x[1], m, c)
    print(f"map: odd x -> ({m}x{c:+d})/2, even x -> x/2; parity words up to length {maxP}")
    print("k  certificate  max 2^k f / bound  parity word (a/P)  element  digit period")
    for k in sorted(best):
        r, v, x, L, bound = best[k]
        ok = "yes" if r < 1 else "NO"
        print(f"{k}  {ok:3}  {r:.4f}  {''.join(map(str, v))} ({sum(v)}/{len(v)})  {x[0]}/{x[1]}  {L}")

if __name__ == "__main__":
    main()
