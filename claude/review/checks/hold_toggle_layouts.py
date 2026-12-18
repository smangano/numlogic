"""Screen of Codex's hold/toggle layout test (board, 2026-12-18 08:41 UTC).

Layout, low bits first: a state field P_q of width a, one cell C_b of width c
per command, an end marker m of width e with its top bit set.
E(q, w) = P_q + 2^a * (sum_i C_{w_i} 2^(c i) + m 2^(c |w|)).
Requirement: the first positive-time return of the orbit of E(q, b w) to the
set of valid encodings is exactly E(q xor b, w).

Part 1  exhaustive search over small layouts (a <= 4, c <= 3, e <= 3, all codes)
        with every word w of length <= 3.  Reports how many layouts satisfy the
        requirement on all of those inputs, and how many inputs the best layout
        gets right.
Part 2  checks the arithmetic fact used in the review: a multiple of 3 has no
        odd predecessor under the shortcut map, so its only predecessors are
        its doubles.

Imports nothing from the repository.
"""
from itertools import product


def T(x):
    return (3 * x + 1) // 2 if x & 1 else x // 2


def enc(P, C, m, a, c, q, w):
    M = 0
    for i, b in enumerate(w):
        M |= C[b] << (c * i)
    M |= m << (c * len(w))
    return P[q] | (M << a)


def valid(x, P, C, m, a, c):
    if (x & ((1 << a) - 1)) not in P:
        return False
    M = x >> a
    while True:
        if M == m:
            return True
        if M < m or (M & ((1 << c) - 1)) not in C:
            return False
        M >>= c


def first_return(x, P, C, m, a, c, cap=5000):
    for _ in range(cap):
        x = T(x)
        if valid(x, P, C, m, a, c):
            return x
        if x in (1, 2):
            return None
    return None


def part1():
    words = [w for n in range(0, 4) for w in product((0, 1), repeat=n)]
    layouts = survivors = 0
    best = (0, None)
    cases = 4 * len(words)
    for a in range(1, 5):
        for c in range(1, 4):
            for e in range(1, 4):
                for P in product(range(1 << a), repeat=2):
                    if P[0] == P[1]:
                        continue
                    for C in product(range(1 << c), repeat=2):
                        if C[0] == C[1]:
                            continue
                        for m in range(1 << (e - 1), 1 << e):
                            layouts += 1
                            good = 0
                            for w in words:
                                for q in (0, 1):
                                    for b in (0, 1):
                                        x = enc(P, C, m, a, c, q, (b,) + w)
                                        good += first_return(x, P, C, m, a, c) == enc(P, C, m, a, c, q ^ b, w)
                            survivors += good == cases
                            if good > best[0]:
                                best = (good, (a, c, e, P, C, m))
    print("part 1: %d layouts, %d inputs each; layouts correct on every input: %d" % (layouts, cases, survivors))
    print("part 1: best layout gets %d of %d right: (a,c,e,P,C,m) = %s" % (best[0], cases, best[1]))


def part2():
    bad = 0
    for y in range(1, 300000):
        if y & 1 and T(y) % 3 == 0:
            bad += 1
    print("part 2: odd y < 300000 with T(y) divisible by 3:", bad)


if __name__ == "__main__":
    part2()
    part1()
