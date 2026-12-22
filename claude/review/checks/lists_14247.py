"""Reachable scanner-state lists of 14247 (PR 36, `extend` and `stack`),
their count, the three-scan width-loss claim, and whether forbidding short
factors in the lists is enough for the deadline n+3.  Finite ranges only."""
import sys, itertools
sys.path.insert(0, "claude/machines"); sys.path.insert(0, "claude/review/checks")
from show import dec
from deadline_14247 import F, C

T = dec(14247, 3)


def raw(q, x):
    y = i = 0
    while x or q != 2:
        q, o = T[q, x & 1]; y |= o << i; i += 1; x >>= 1
    return y


def extend(qs, b):
    out = []
    for q in qs:
        q, b = T[q, b]; out.append(q)
    out.append(T[0, b][0])
    return tuple(out)


def stack(qs):
    y = i = 0; qs = list(qs)
    for _ in range(4 * len(qs) + 8):
        b = 0
        for k, q in enumerate(qs): qs[k], b = T[q, b]
        y |= b << i; i += 1
    return y


def time(x):
    t = 0
    while x not in C and t < 5000: x = F(x); t += 1
    return t


def main():
    for w in range(5, 13):
        worst = max(w - raw(c, raw(b, raw(a, x))).bit_length()
                    for x in range(1 << (w - 1), 1 << w)
                    for a, b, c in itertools.product(range(3), repeat=3))
        print("width", w, "largest loss over three raw scans from any states:", worst)
    reach = {0: {()}}
    for n in range(1, 17):
        reach[n] = {extend(q, b) for q in reach[n - 1] for b in (0, 1)}
    print("reachable lists by n:", [len(reach[n]) for n in range(1, 17)])
    print("distinct outputs by n:", [len({stack(q) for q in reach[n]}) for n in range(1, 17)])
    for K in (2, 3, 4, 5):
        allowed = set(t for n in range(K, 17) for qs in reach[n]
                      for t in zip(*[qs[i:] for i in range(K)]))
        row = []
        for n in (8, 10, 12, 14):
            words = [()]
            for _ in range(n):
                words = [w + (q,) for w in words for q in range(3)
                         if len(w) < K - 1 or w[len(w) - K + 1:] + (q,) in allowed]
            words = [w for w in words if w[-1] != 0]
            row.append((n, len(words), len(reach[n]),
                        max(time(stack(w)) - (n + 3) for w in words)))
        print("factors of length", K, "allowed", len(allowed),
              "(n, lists allowed, lists reachable, worst time minus (n+3)):", row)


if __name__ == "__main__":
    main()
