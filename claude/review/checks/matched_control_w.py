"""Checks on Codex's proposed matched control W (board, 2026-12-17 23:34).

W halves even inputs and sends odd x to (x >> 1) | (x + 1) | ((x & (x + 1)) << 1).
U is the convergent five-state machine, taken from window_graph.py in this
directory (the only import; nothing else from the repository is used).

1. The closed form: for x = h*2^(k+1) + 2^k - 1 (k >= 1 trailing ones),
   W(x) = 2^k * (h | 2h | 4h | 1) + 2^(k-1) - 1, and W always gains exactly one bit.
2. U and W have the same binary-length history for as long as the first run of
   odd ticks (or of halvings) lasts, and the same first-miss sets for the
   width-residue readers with moduli (2,3) and (4,3).
3. U reaches 1 from every seed tested; W escapes from every seed that ever
   becomes 2^k - 1 with k >= 2.
4. Beyond the first miss: number of seeds missed at each later tick, U against W.
"""
from math import lcm
from pathlib import Path
from runpy import run_path

here = Path(__file__).resolve().parent
U = {n: s for n, s, _ in run_path(str(here / "window_graph.py"))["MACHINES"]}["machine U"]


def W(x):
    return x >> 1 if x % 2 == 0 else (x >> 1) | (x + 1) | ((x & (x + 1)) << 1)


def missed(x, y, moduli):
    a, b = x.bit_length(), y.bit_length()
    return a != b and all(a % d == b % d for d in moduli)


def part1(limit):
    for x in range(1, limit, 2):
        k = ((x + 1) & -(x + 1)).bit_length() - 1
        h = x >> (k + 1)
        y = W(x)
        assert y == (1 << k) * (h | 2 * h | 4 * h | 1) + (1 << (k - 1)) - 1, x
        assert y.bit_length() == x.bit_length() + 1, x
    print("1. closed form and one-bit gain hold for every odd x below", limit)


def part2(limit):
    for x in range(1, limit + 1):
        u = w = x
        odd = x % 2
        while u % 2 == odd and w % 2 == odd and u > 1 and w > 1:
            u, w = U(u), W(w)
            assert u.bit_length() == w.bit_length(), x
        assert (u % 2 == odd) == (w % 2 == odd), x          # first runs end together
    for moduli in ((2, 3), (4, 3)):
        depth = lcm(*moduli)
        for x in range(1, limit + 1):
            u = w = x
            for t in range(1, depth + 1):
                u, w = U(u), W(w)
                assert missed(x, u, moduli) == missed(x, w, moduli), (x, t)
    print("2. same length history through the first run, and identical misses through "
          "the first missed tick, for seeds up to", limit)


def part3(limit, ticks):
    conv = esc = other = 0
    for x in range(2, limit + 1):
        u = x
        for _ in range(100000):
            if u == 1:
                break
            u = U(u)
        conv += u == 1
        w = x
        fate = "other"
        for _ in range(ticks):
            if w == 1:
                fate = "one"
                break
            if w > 3 and (w & (w + 1)) == 0:
                fate = "escape"
                break
            w = W(w)
        esc += fate == "escape"
        other += fate == "other"
    print("3. seeds 2..%d: U reaches 1 from %d; W hits 2^k-1 (k>=2), hence escapes, from %d; "
          "W undecided within %d ticks: %d; W reaches 1: %d"
          % (limit, conv, esc, ticks, other, limit - 1 - esc - other))


def part4(moduli, limit, horizon):
    depth = lcm(*moduli)
    print("4. moduli %s, seeds 1..%d, seeds missed at each tick (U | W):" % (moduli, limit))
    cu = [0] * (horizon + 1)
    cw = [0] * (horizon + 1)
    for x in range(1, limit + 1):
        u = w = x
        for t in range(1, horizon + 1):
            u, w = U(u), W(w)
            cu[t] += missed(x, u, moduli)
            cw[t] += missed(x, w, moduli)
    for t in range(depth, horizon + 1):
        print("   tick %3d: %6d | %6d" % (t, cu[t], cw[t]))


if __name__ == "__main__":
    part1(1 << 16)
    part2(4096)
    part3(4096, 400)
    part4((2, 3), 4096, 30)
