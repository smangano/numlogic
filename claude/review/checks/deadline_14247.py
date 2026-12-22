"""Time for 14247 to reach its two known cycles, exactly, for every seed
below 2^NB, and the worst seeds per bit length (board 2026-12-22 11:17 UTC).
Finite enumeration only."""
import sys
from array import array
sys.path.insert(0, "claude/machines")
from show import dec, step

T = dec(14247, 3)
C = {0, 1, 15, 29, 58, 117, 30, 59}


def F(x):
    q, y, i = 0, 0, 0
    while x or q != 2:          # state C (2) on zeros is silent and absorbing
        q, o = T[q, x & 1]
        y |= o << i
        i += 1; x >>= 1
    return y >> 1


def main(NB):
    for x in range(1 << 12):
        assert F(x) == step(T, 3, x), x
    N = 1 << NB
    t = array("i", [-1]) * N
    for c in C: t[c] = 0
    extra = {}
    def time(x):
        path = []
        while True:
            v = t[x] if x < N else extra.get(x, -1)
            if v >= 0: break
            path.append(x); x = F(x)
            if len(path) > 100000: raise RuntimeError(path[0])
        for p in reversed(path):
            v += 1
            if p < N: t[p] = v
            else: extra[p] = v
        return v
    print("n  worst time  minus 2n  count at worst  worst seed (low bit first)")
    for n in range(1, NB + 1):
        best, arg, cnt = -1, 0, 0
        for x in range(1 << (n - 1), 1 << n):
            v = time(x)
            if v > best: best, arg, cnt = v, x, 1
            elif v == best: cnt += 1
        print(n, best, best - 2 * n, cnt, bin(arg)[2:][::-1])


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 20)
