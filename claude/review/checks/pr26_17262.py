"""Plain-machine replay of the statements in PR 26 (17262, board 2026-12-21 09:45 UTC).

Uses only claude/machines/show.py. Checks, below 2^18 unless stated:
  even:            F(2u) = 2 F(u) + u mod 2
  descent:         for prices i+1, 2^i and a random increasing price list:
                   equal on E, strictly less off E, and even x saves at least the lowest price
  reaches/settles: F^t(x) is in E for t = V(x), and V(x) <= w(w-1)/2
  return_iff:      the only return times of a positive x are even, and only on E (times 1..6)
  tick25803:       same tick as 17262
  tick13173:       F_13173(x) // 2 = F_17262(x // 2), and a repeat by V(x // 2) + 4

Run: python3 -B claude/review/checks/pr26_17262.py
"""
import os, sys, random

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "..", "machines"))
from show import dec, step

T = dec(17262, 3)
F = lambda x: step(T, 3, x)


def inE(x): return all((x >> i) & 1 for i in range(0, x.bit_length(), 2))
def cost(p, x): return sum(p[i] for i in range(x.bit_length()) if not (x >> i) & 1)


def main():
    N = 18
    rng = random.Random(3)
    rnd = [1]
    for _ in range(40): rnd.append(rnd[-1] + rng.randrange(1, 9))
    prices = {"i+1": [i + 1 for i in range(41)], "2^i": [1 << i for i in range(41)], "random": rnd}
    Fx = [F(x) for x in range(1 << N)]
    assert all(Fx[2 * u] == 2 * Fx[u] + u % 2 for u in range(1 << (N - 1)))
    for name, p in prices.items():
        for x in range(1, 1 << N):
            a, b = cost(p, Fx[x]), cost(p, x)
            assert (a == b) if inE(x) else (a < b), (name, x)
            if x % 2 == 0: assert a + p[0] <= b, (name, x)
    print("even recurrence and descent (three price lists) hold below 2^%d" % N)
    V = prices["i+1"]; worst = 0
    for x in range(1, 1 << N):
        w = x.bit_length(); v = cost(V, x)
        assert v <= w * (w - 1) // 2
        y = x; t = 0
        while not inE(y): y = F(y); t += 1
        assert t <= v and y > 0
        worst = max(worst, t)
        assert F(F(y)) == y and F(y) != y
    print("every positive x below 2^%d enters E within V(x) ticks; slowest entry: %d ticks" % (N, worst))
    for x in range(1, 1 << 14):
        y = x
        for p in range(1, 7):
            y = F(y)
            assert (y == x) == (p % 2 == 0 and inE(x)), (x, p)
    print("return times 1..6 below 2^14 match return_iff")
    A = dec(25803, 3); B = dec(13173, 3)
    assert all(step(A, 3, x) == Fx[x] for x in range(1 << N))
    assert all(step(B, 3, x) // 2 == Fx[x // 2] for x in range(1 << N))
    late = 0
    for x in range(1, 1 << 14):
        cap = cost(V, x // 2) + 4; seen = {}; y = x; hit = False
        for t in range(cap + 1):
            if y in seen: hit = True; break
            seen[y] = t; y = step(B, 3, y)
        late += not hit
    print("25803 has the same tick; 13173 projects as stated; 13173 starts below 2^14 with no repeat by V(x//2)+4: %d" % late)


if __name__ == "__main__":
    main()
