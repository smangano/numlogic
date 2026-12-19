"""Checks for Codex's frequency-interval deductions (board 2026-12-19 07:32, 07:34;
notes/lattice-signed-census.md, "Which periods the interval alone rules out").

1. Brute-force count of lengths L with no integer e, 7L < 19e and 65e < 24L.
2. The two-coordinate rational cycle for (L, e) = (149, 55) and a few other
   admissible pairs: iterate the lattice map on 2-adic rationals (odd
   denominators; parity of x = parity of its numerator) and confirm the word
   A^a E^e, least period L, both coordinates essential, odd together once.
"""
from fractions import Fraction as F


def admissible(L):
    return any(7 * L < 19 * e and 65 * e < 24 * L for e in range(L + 1))


def part1():
    excluded = [L for L in range(1, 3000) if not admissible(L)]
    print("excluded lengths: total %d, largest %d, below 149: %d, 149..1235: %d"
          % (len(excluded), max(excluded), sum(L < 149 for L in excluded),
             sum(149 <= L <= 1235 for L in excluded)))
    print("admissible below 149:", [L for L in range(1, 149) if admissible(L)],
          " first admissible from 149:", [L for L in range(149, 200) if admissible(L)][:4])


def par(x):
    assert x.denominator % 2 == 1
    return x.numerator % 2


def step(z):
    if all(par(x) == 0 for x in z):
        return tuple(x / 2 for x in z), "E"
    return tuple((3 * x + par(x)) / 2 for x in z), "A"


def part2():
    for L, e in [(149, 55), (160, 59), (168, 62), (233, 86)]:
        if not (7 * L < 19 * e and 65 * e < 24 * L):
            print(L, e, "not in the interval")
            continue
        a = L - e
        D = 2 ** L - 3 ** a
        z0 = (F(3 * (3 ** (a - 1) - 2 ** (a - 1)), D), F(5 * 2 ** (a - 2), D))
        z, w, both, period = z0, [], 0, None
        for t in range(1, L + 1):
            if all(par(x) == 1 for x in z):
                both += 1
            z, c = step(z)
            w.append(c)
            if z == z0:
                period = t
                break
        word = "".join(w)
        print("(L,e)=(%d,%d): sign of D %+d, least period %s, word A^%d E^%d: %s, odd together %d time(s), "
              "second coordinate an integer: %s"
              % (L, e, 1 if D > 0 else -1, period, a, e, word == "A" * a + "E" * e, both,
                 z0[1].denominator == 1))
        # each coordinate alone (other set to 0) must fail to reproduce the word
        for k in range(2):
            solo = tuple(z0[i] if i == k else F(0) for i in range(2))
            zz, ww = solo, []
            for _ in range(L):
                zz, c = step(zz)
                ww.append(c)
            print("    coordinate %d alone follows the same word: %s" % (k + 1, "".join(ww) == word))


if __name__ == "__main__":
    part1()
    part2()
