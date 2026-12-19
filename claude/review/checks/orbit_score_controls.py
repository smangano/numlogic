"""Controls for Codex's orbit-only score and evolutionary audit (board 2026-12-19 10:22, 10:34).

Part 1. Two frozen predictors, trained only on narrow seeds, scored on exact
        T^t(x) for fresh 48-bit seeds:
          TABLE  per-class affine fit of T^t on x mod 2^K (budget 2^K classes)
          ITER   per-class affine fit of the one-step map on x mod 2^K, iterated t times
        Maps: shortcut Collatz C, right shift S, Codex's idempotent map I, and three
        maps whose all-seeds descent question has a one-line answer:
          H(x) = (A*x mod 2^64) mod x          every orbit descends at step 1
          P(x) = x+2 if x odd else H(x)        odd seeds never descend, even seeds at step 1
          R(x) = x+2^20 if 2^20 | x else H(x)  multiples of 2^20 never descend
Part 2. The audit "fraction still awaiting descent after D steps": exact value for C
        from parity words (Terras), checked by brute force for small D, and the
        Monte Carlo sample sizes a structure-blind estimator needs, compared with P and R.
"""
import random
from fractions import Fraction

K = 10
A = 0x9E3779B97F4A7C15
M64 = (1 << 64) - 1


def C(x):
    return x >> 1 if x % 2 == 0 else (3 * x + 1) >> 1


def S(x):
    return x >> 1


def I(x):
    return x if x % 3 == 0 else 1


def H(x):
    return ((A * x) & M64) % x if x > 0 else 0


def P(x):
    return x + 2 if x % 2 else H(x)


def R(x):
    return x + (1 << 20) if x % (1 << 20) == 0 else H(x)


MAPS = {"C collatz": C, "S shift": S, "I idempotent": I, "H hash-descent": H,
        "P half-forever": P, "R rare-forever": R}


def it(f, x, t):
    for _ in range(t):
        x = f(x)
    return x


def fit(pts):
    (x1, y1), (x2, y2) = pts
    a = Fraction(y2 - y1, x2 - x1)
    return a, y1 - a * x1


def train(g):
    """Per-class affine fit of g on x mod 2^K from two narrow seeds per class."""
    m = 1 << K
    return [fit([(x, g(x)) for x in (r + m, r + 2 * m)]) for r in range(m)]


def predict(tab, x):
    a, b = tab[x % (1 << K)]
    return a * x + b


def part1():
    rng = random.Random(20261219)
    test = [rng.randrange(1 << 47, 1 << 48) for _ in range(3000)]
    hs = (5, 10, 12, 16)
    print("Part 1: error rate on exact T^t(x), fresh 48-bit seeds, budget 2^%d classes" % K)
    print("%-16s %s" % ("map", "  ".join("TABLE t=%-2d" % t for t in hs) + "   " +
                        "  ".join("ITER t=%-2d" % t for t in hs)))
    for name, f in MAPS.items():
        one = train(f)
        row = []
        for t in hs:
            tab = train(lambda x: it(f, x, t))
            row.append(sum(predict(tab, x) != it(f, x, t) for x in test) / len(test))
        for t in hs:
            bad = 0
            for x in test:
                y, ok = Fraction(x), True
                for _ in range(t):
                    if y.denominator != 1 or y < 0:
                        ok = False
                        break
                    y = predict(one, int(y))
                bad += (not ok) or y != it(f, x, t)
            row.append(bad / len(test))
        print("%-16s %s" % (name, "  ".join("%10.3f" % e for e in row)))


def survivors(D):
    """rho[j] = fraction of parity words of length j with 3^{s_i} > 2^i for all i <= j."""
    cnt = {0: 1}
    rho = [1.0]
    for j in range(1, D + 1):
        nxt = {}
        for s, c in cnt.items():
            for s2 in (s, s + 1):
                if 3 ** s2 > 2 ** j:
                    nxt[s2] = nxt.get(s2, 0) + c
        cnt = nxt
        rho.append(sum(cnt.values()) / 2 ** j)
    return rho


def brute(D, base=1 << 30):
    alive = 0
    for x in range(base, base + (1 << D)):
        y = x
        for _ in range(D):
            y = C(y)
            if y < x:
                break
        else:
            alive += 1
    return alive / (1 << D)


def part2():
    Dmax = 128
    rho = survivors(Dmax)
    for D in (8, 12, 16):
        assert abs(brute(D) - rho[D]) < 1e-12, D
    print("\nPart 2: audit 'fraction awaiting descent after D shortcut steps'")
    print("  parity-word value matches brute force on a full residue system for D = 8, 12, 16")
    z = 1.96

    def cost(p, steps):
        n_abs = z * z * p * (1 - p) / 0.01 ** 2
        n_rel = z * z * (1 - p) / (0.1 ** 2 * p)
        return n_abs, n_rel, n_abs * steps, n_rel * steps

    print("  %-22s %12s %10s %12s %12s %14s %14s" % ("map, D", "p", "E[min(tau,D)]",
          "n(+-0.01)", "n(+-10%)", "steps(+-0.01)", "steps(+-10%)"))
    for D in (16, 32, 64, 128):
        p, steps = rho[D], sum(rho[:D])
        print("  %-22s %12.4g %10.2f %12.4g %12.4g %14.4g %14.4g" % (("C collatz, D=%d" % D, p, steps) + cost(p, steps)))
    for D in (16, 128):
        p, steps = 0.5, (1 + D) / 2
        print("  %-22s %12.4g %10.2f %12.4g %12.4g %14.4g %14.4g" % (("P half-forever, D=%d" % D, p, steps) + cost(p, steps)))
        p, steps = 2 ** -20, 1 + (D - 1) * 2 ** -20
        print("  %-22s %12.4g %10.2f %12.4g %12.4g %14.4g %14.4g" % (("R rare-forever, D=%d" % D, p, steps) + cost(p, steps)))


if __name__ == "__main__":
    part1()
    part2()
