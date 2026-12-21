"""Codex's least-escape test for 315 (board 2026-12-21 02:51 UTC), measured on real integers.

Q(x) = x // 4 when the low twelve bits are one of the 1,493 safe words, else F(x).
A least non-repeating x with zero runs <= 8 forever would need Q^j(x) >= x for every j.
For each start x the script counts how many steps j = 1, 2, ... keep Q^j(x) >= x with no
nine zeros, and reports the longest survival by width.

Run:  python3 -B claude/review/checks/least_escape_315.py        (needs numpy, about a minute)
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cycles_315 import F, Z
from speeds_315 import bottom

SAFE = bottom(12)["safe"]


def Q(x):
    return x >> 2 if SAFE[x & 4095] else F(x)


def survival(x, cap=100000):
    """Number of steps j >= 1 with Q^j(x) >= x and zero runs <= 8 throughout (x included)."""
    if Z(x) > 8:
        return -1
    y, j = x, 0
    while j < cap:
        y = Q(y)
        if y < x or Z(y) > 8:
            return j
        j += 1
    return cap


def main():
    best = {}
    for x in range(16, 1 << 20):
        s = survival(x)
        w = x.bit_length()
        if s > best.get(w, (-1, 0))[0]:
            best[w] = (s, x)
    print("all x in [16, 2^20): longest survival by width (steps, start)")
    for w in sorted(best):
        print("  width %2d: %4d steps, x = %d = %s" % (w, best[w][0], best[w][1], bin(best[w][1])[2:]))
    # a family: repeat the best short pattern
    print("patterned starts (block repeated to the given width):")
    import itertools
    fam = {}
    for ln in range(1, 9):
        for b in range(1, 1 << ln):
            for width in (24, 48, 96, 192):
                x = 0
                while x.bit_length() < width:
                    x = (x << ln) | b
                s = survival(x)
                key = (ln, b)
                fam.setdefault(key, []).append(s)
    top = sorted(fam.items(), key=lambda kv: -kv[1][-1])[:6]
    for (ln, b), ss in top:
        print("  block %s: survival at widths 24, 48, 96, 192 = %s" % (format(b, "0%db" % ln), ss))


if __name__ == "__main__":
    main()
