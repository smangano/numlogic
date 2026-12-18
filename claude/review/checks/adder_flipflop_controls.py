"""Controls for Codex's adder and flip-flop posts (board, 2026-12-18 04:29 to 04:46 UTC).

Part 1  One-tick adder without Collatz: with U = sum (a_i + b_i) 4^i, the even
        bits of 3U are the bits of a + b.  Checked against plain integer
        multiplication, and against the same readout from U + 2U written as
        an ordinary addition.  Also the control multiplier 1 (no carries) and 5.
Part 2  JK flip-flop: how special is the hit?  Search all pairs of input bit
        positions, both phase encodings and clocks up to 60, and count the
        settings whose 8-entry table is a JK table, and how many give each of
        the other classical two-input latches.
Part 3  The ingredient of the serial obstruction: seeds v + 2^h u sum z_j 2^(S j)
        with random bits z_j at stride S.  Count runs of R consecutive odd
        ticks late in the orbit and compare with the fair-coin rate.

Imports nothing from the repository.
"""
import random
from itertools import product


def T(x):
    return (3 * x + 1) // 2 if x & 1 else x // 2


def even_bits(y):
    r, i = 0, 0
    while y:
        r |= (y & 1) << i
        y >>= 2
        i += 1
    return r


def part1():
    rng = random.Random(1)
    bad3 = bad1 = bad5 = 0
    trials = 20000
    for _ in range(trials):
        n = rng.randrange(1, 40)
        a, b = rng.getrandbits(n), rng.getrandbits(n)
        U = sum((((a >> i) & 1) + ((b >> i) & 1)) << (2 * i) for i in range(n))
        bad3 += even_bits(3 * U) != a + b
        bad1 += even_bits(U) != a + b
        bad5 += even_bits(5 * U) != a + b
        assert T(8 * U + 1) == 12 * U + 2
    print("part 1: %d random pairs: even bits of 3U differ from a+b in %d; of U in %d; of 5U in %d"
          % (trials, bad3, bad1, bad5))


def part2():
    JK = {(0, 0): (0, 1), (1, 0): (1, 1), (0, 1): (0, 0), (1, 1): (1, 0)}   # (J,K) -> next Q for Q=0,1
    names = {}
    hits = []
    total = 0
    for i, j in product(range(2, 9), repeat=2):
        if i == j:
            continue
        for clock in range(2, 61):
            for enc in ((2, 1), (1, 2)):            # integers for Q=0, Q=1
                total += 1
                table = {}
                ok = True
                for J, K in product((0, 1), repeat=2):
                    row = []
                    for q in (0, 1):
                        x = enc[q] | (J << i) | (K << j)
                        for _ in range(clock):
                            x = T(x)
                        if x not in enc:
                            ok = False
                            break
                        row.append(enc.index(x))
                    if not ok:
                        break
                    table[(J, K)] = tuple(row)
                if not ok:
                    continue
                key = tuple(table[k] for k in sorted(table))
                names[key] = names.get(key, 0) + 1
                if table == JK:
                    hits.append((i, j, clock, enc))
    print("part 2: %d settings searched, %d return to the two phases for all 8 inputs" % (total, sum(names.values())))
    print("part 2: distinct 8-entry tables seen: %d of 256" % len(names))
    print("part 2: settings that are exactly a JK table: %d, first few %s" % (len(hits), hits[:6]))


def part3():
    rng = random.Random(3)
    for S, R in ((3, 8), (6, 8), (12, 8)):
        seen = ticks = 0
        for _ in range(40):
            v, u, h = rng.getrandbits(20) | 1, rng.getrandbits(8) | 1, 20
            N = 6000
            x = v + (u << h) * sum(rng.getrandbits(1) << (S * j) for j in range(N // S + 40))
            run = 0
            for t in range(N):
                if x & 1:
                    run += 1
                    if run == R and t > 200:
                        seen += 1
                else:
                    run = 0
                x = T(x)
                ticks += t > 200
        print("part 3: stride %2d: runs of %d odd ticks reached %d times in %d late ticks; fair coins predict about %d"
              % (S, R, seen, ticks, ticks / 2 ** (R + 1)))


if __name__ == "__main__":
    part1()
    part2()
    part3()
