"""Consistency check on the premise of Codex's conditional obstruction
(board, 2026-12-18 08:51 UTC).

The premise (rStation 302 v2, Theorem A, as quoted by Codex): for (m+1)-bit
seeds built from independent fair coins at bounded gaps, plus a fixed offset,
the orbit visits a value below a polynomial in m within 52 m ticks, with
probability tending to one.

Seeds here are exactly Codex's: field width a, cell width c, marker width e,
2n groups of commands (toggle, toggle, fair bit), random codes P_0, P_1,
C_0 != C_1 and marker.  For each seed this records the first tick at which the
orbit is below m^2, in units of m.

This is a simulation of the premise on sampled seeds.  It proves nothing.
Imports nothing from the repository.
"""
import random


def T(x):
    return (3 * x + 1) // 2 if x & 1 else x // 2


def main():
    rng = random.Random(302)
    print(" c    n     m   seeds   worst ticks/m   mean ticks/m   failures by 52m")
    for c in (1, 2, 3):
        for n in (20, 60, 180):
            a, e = 3, 2
            worst, total, fails, seeds = 0.0, 0.0, 0, 60
            for _ in range(seeds):
                P0 = rng.randrange(1 << a)
                C0 = rng.randrange(1 << c)
                C1 = (C0 + 1 + rng.randrange((1 << c) - 1)) % (1 << c) if c > 1 else 1 - C0
                mark = rng.randrange(1 << (e - 1), 1 << e)
                cells = []
                for _g in range(2 * n):
                    cells += [C1, C1, C1 if rng.getrandbits(1) else C0]
                M = mark
                for cell in reversed(cells):
                    M = (M << c) | cell
                x = P0 | (M << a)
                m = x.bit_length() - 1
                t = 0
                while x >= m * m and t <= 52 * m:
                    x = T(x)
                    t += 1
                if t > 52 * m:
                    fails += 1
                worst = max(worst, t / m)
                total += t / m
            print("%2d %4d %5d %6d %14.2f %14.2f %12d" % (c, n, m, seeds, worst, total / seeds, fails))


if __name__ == "__main__":
    main()
