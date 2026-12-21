"""Codex's one-bit refinement for 40590 (board 2026-12-21 06:29 UTC).

S = w + 6Z + [q = 1] + 3b, where b starts at 1 and is cleared when the scan reads
a 0 in state 1 or 2. Checks the strict drop, the all-ones orbits, the summed score
H = Z(x) + Z(F x), and how the flag relates to the next tick's zero count.

Run: python3 -B claude/review/checks/flag_40590.py
"""
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "..", "machines"))
from show import dec, step

T = dec(40590, 3)


def obs(x):
    q = 0; b = 1; z = 0; w = x.bit_length()
    while x:
        d = x & 1
        if d == 0:
            z += 1
            if q in (1, 2): b = 0
        q = T[q, d][0]; x >>= 1
    return w, z, q, b


def S(x):
    w, z, q, b = obs(x)
    return w + 6 * z + (q == 1) + 3 * b


def main():
    N = 20
    bad = flat = hbad = 0
    tab = {}
    for x in range(1, 1 << N):
        y = step(T, 3, x); w, z, q, b = obs(x); zy = obs(y)[1]
        if z:
            bad += S(y) >= S(x)
            hbad += zy + obs(step(T, 3, y))[1] >= z + zy
            k = (b, x & 1, zy < z); tab[k] = tab.get(k, 0) + 1
        else:
            flat += S(y) != S(x)
    print("with a zero present, below 2^%d: non-drops of S: %d; non-drops of H: %d" % (N, bad, hbad))
    print("zero-free words where S changes:", flat)
    print("(flag b, low bit, zero count falls next tick) -> count:", sorted(tab.items()))
    print("19 -> 57 -> 127:", [S(v) for v in (19, 57, 127)])


if __name__ == "__main__":
    main()
