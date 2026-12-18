"""Controls for Codex's "programmable truth table" posts (board, 2026-12-18 04:07 and 04:10 UTC).

Model under test: seed p + 2^k z with 0 < p < 2^k and a u-bit input z; run the
shortcut Collatz map T for k + d ticks; read the parity.

Part 1  reproduces Codex's counts and its full adder.
Part 2  checks the identity T^k(p + 2^k z) = T^k(p) + 3^s z, where s is the
        number of odd ticks of p among the first k.  After the prefix has been
        consumed the state is an affine function of the input.
Part 3  therefore the table is f(z) = Phi_d(3^s z + c), where Phi_d(x) is the
        parity of T^d(x), a fixed function of x mod 2^(d+1).  For each u this
        finds the least d at which slopes 3^s and all offsets c give every table.
Part 4  control: replace Phi_d by one bit of a random bijection of the residues
        mod 2^(d+1) (no Collatz anywhere) and count tables at Codex's sizes.

Imports nothing from the repository.
"""
import random


def T(x):
    return (3 * x + 1) // 2 if x & 1 else x // 2


def it(x, n):
    for _ in range(n):
        x = T(x)
    return x


def part1():
    for u, k, d in ((2, 6, 5), (3, 12, 10)):
        tabs = {tuple(it(p + (z << k), k + d) & 1 for z in range(1 << u))
                for p in range(1, 1 << k)}
        print("part 1: (u,k,d)=(%d,%d,%d): %d of %d tables" % (u, k, d, len(tabs), 1 << (1 << u)))
    print("part 1: full adder, p=7919, k=13, 24 ticks, y mod 4:",
          [it(7919 + 8192 * z, 24) % 4 for z in range(8)])


def part2():
    bad = 0
    for k in (6, 12, 13):
        for p in range(1, 1 << k):
            s, x = 0, p
            for _ in range(k):
                s += x & 1
                x = T(x)
            for z in range(8):
                bad += it(p + (z << k), k) != x + 3 ** s * z
    print("part 2: violations of T^k(p + 2^k z) = T^k(p) + 3^s z for k in (6,12,13), all p, z < 8:", bad)


def column(d):
    N = 1 << (d + 1)
    return [it(x, d) & 1 for x in range(N)], N


def tables(col, N, u, slopes):
    out = set()
    for a in slopes:
        for c in range(N):
            out.add(tuple(col[(a * z + c) % N] for z in range(1 << u)))
    return out


def part3():
    for u in (1, 2, 3):
        for d in range(1, 14):
            col, N = column(d)
            slopes = {pow(3, s, N) for s in range(N)}
            if len(tables(col, N, u, slopes)) == 1 << (1 << u):
                print("part 3: u=%d: every table already at d=%d (column period %d, %d slopes)"
                      % (u, d, N, len(slopes)))
                break


def part4(trials=20):
    rng = random.Random(20261218)
    for u, d in ((2, 5), (3, 10)):
        N = 1 << (d + 1)
        slopes = {pow(3, s, N) for s in range(N)}
        full = 0
        for _ in range(trials):
            perm = list(range(N))
            rng.shuffle(perm)
            col = [perm[x] & 1 for x in range(N)]
            full += len(tables(col, N, u, slopes)) == 1 << (1 << u)
        print("part 4: random balanced column, u=%d, d=%d: all %d tables in %d of %d trials"
              % (u, d, 1 << (1 << u), full, trials))


if __name__ == "__main__":
    part1()
    part2()
    part3()
    part4()
