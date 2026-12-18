"""Checks for the "hidden, not lost" discussion (board, 2026-12-18 00:04-00:08).

U is the convergent five-state machine from window_graph.py in this directory
(the only import).  W is Codex's control.

1. Codex's family: 2r-1 bits, every even position 1, bit 1 zero, free bits b_j
   at odd j = 3..2r-3.  Claim: U(x) = 2^(2r-1) + sum 3*b_j*2^(j-1) (injective),
   W(x) = 2^(2r) - 2 (constant).
2. Smallest test of "can an observer of fixed end windows certify progress for U?"
   Search orbit pairs (x, U^d x) whose endpoint is wider by a positive multiple of
   L and has the same top k bits and the same bottom b bits as the seed.  Such a
   pair is invisible to any comparison that sees only the two widths modulo
   periods dividing L and those end windows.  Whether every bounded two-ends
   reader must MISS it needs a middle-run rejection lemma that nobody has stated,
   so a hit here is a candidate, not a theorem.
"""
from pathlib import Path
from runpy import run_path
from itertools import product

here = Path(__file__).resolve().parent
U = {n: s for n, s, _ in run_path(str(here / "window_graph.py"))["MACHINES"]}["machine U"]


def W(x):
    return x >> 1 if x % 2 == 0 else (x >> 1) | (x + 1) | ((x & (x + 1)) << 1)


def part1(rmax):
    for r in range(3, rmax + 1):
        odd = list(range(3, 2 * r - 2, 2))
        images = set()
        for bits in product((0, 1), repeat=len(odd)):
            x = sum(1 << j for j in range(0, 2 * r - 1, 2)) + sum(b << j for b, j in zip(bits, odd))
            assert U(x) == (1 << (2 * r - 1)) + sum(3 * b << (j - 1) for b, j in zip(bits, odd)), (r, x)
            assert W(x) == (1 << (2 * r)) - 2, (r, x)
            images.add(U(x))
        assert len(images) == 1 << len(odd)
    print("1. formulas hold for r = 3..%d: U is injective on the family, W is constant" % rmax)


def part2(logN, depth, Ls=(2, 6, 12), ks=(2, 4, 6), bs=(2, 4)):
    first = {}
    count = {}
    for x in range(2, 1 << logN):
        wx = x.bit_length()
        y = x
        for d in range(1, depth + 1):
            y = U(y)
            if y == 1:
                break
            g = y.bit_length() - wx
            if g <= 0 or g % 2:
                continue
            for L in Ls:
                if g % L:
                    continue
                for k in ks:
                    if wx < k + max(bs) or (x >> (wx - k)) != (y >> (y.bit_length() - k)):
                        continue
                    for b in bs:
                        if (x ^ y) & ((1 << b) - 1):
                            continue
                        key = (L, k, b)
                        count[key] = count.get(key, 0) + 1
                        if key not in first or d < first[key][0]:
                            first[key] = (d, x, y)
    print("2. seeds 2..2^%d, depth up to %d, machine U" % (logN, depth))
    print("    L  k  b   pairs   first depth   example")
    for L in Ls:
        for k in ks:
            for b in bs:
                key = (L, k, b)
                if key in first:
                    d, x, y = first[key]
                    print("   %2d %2d %2d  %6d   %5d         %d -> %d  (%s -> %s)"
                          % (L, k, b, count[key], d, x, y, bin(x)[2:], bin(y)[2:]))
                else:
                    print("   %2d %2d %2d       0       -" % (L, k, b))


if __name__ == "__main__":
    part1(9)
    part2(16, 80)
