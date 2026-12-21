"""Codex's finite-memory cut on 315 (board 2026-12-21 11:50 and 11:52 UTC), tested on random memories.

Base four, high digit first: Z(h, 4r) = 21 (201)^(h-1) 2012 (1212)^r.
For a finite memory read low bit first (here: the scanner's own state paired with a random
DFA), choose r past the preperiod of the block 1212 (period a), then s past the preperiod of
the block 201 after 2012 (period b), and j = lcm(a, b). Claims replayed:
  X = Z(h, 4r), Y = F^(12 j)(X) = Z(h - j, 4(r + j))
  the high word above the cut is the same in X and Y, at bit offsets d and d + 2j
  the memory is in the same state at the cut in both
  X first meets a two-cycle at tick 12h - 2
Also the three-state case for k = 0..12 with h = k + 22.

Run: python3 -B claude/review/checks/memory_cut_315.py
"""
import os, sys, random
from math import gcd

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "..", "machines"))
from show import dec, step

T = dec(315, 3)
F = lambda x: step(T, 3, x)


def Z(h, r4):
    return int("21" + "201" * (h - 1) + "2012" + "1212" * (r4 // 4), 4)


def bits_low_first(digits):     # base-four string, high digit first
    out = []
    for ch in reversed(digits):
        v = int(ch); out += [v & 1, v >> 1]
    return out


def entry(x, cap):
    t = 0; a = x; b = F(F(x))
    while a != b and t < cap:
        a = F(a); b = F(b); t += 1
    return t


def test(n_states, rng, counter=False):
    if counter:    # count the ones modulo n_states: long, unequal periods on the two blocks
        delta = [[m, (m + 1) % n_states] for m in range(n_states)]
    else:
        delta = [[rng.randrange(n_states) for _ in (0, 1)] for _ in range(n_states)]
    def run(state, bits):
        q, m = state
        for b in bits:
            m = delta[m][b]; q = T[q, b][0]
        return q, m
    def cycle_entry(state, block):
        seen = {}; i = 0
        while state not in seen:
            seen[state] = i; state = run(state, block); i += 1
        return seen[state], i - seen[state], state      # preperiod, period
    B1, B2, MID = bits_low_first("1212"), bits_low_first("201"), bits_low_first("2012")
    r, a, _ = cycle_entry((0, 0), B1)
    st = (0, 0)
    for _ in range(r): st = run(st, B1)
    st = run(st, MID)
    s, b, _ = cycle_entry(st, B2)
    j = a * b // gcd(a, b)
    h = s + j + 3
    X = Z(h, 4 * r); Y = X
    for _ in range(12 * j): Y = F(Y)
    assert Y == Z(h - j, 4 * (r + j)), "orbit identity"
    d = 2 * (3 * (s + j) + 4 + 4 * r)
    assert X >> d == Y >> (d + 2 * j), "same high word"
    low = lambda x, n: [(x >> i) & 1 for i in range(n)]
    assert run((0, 0), low(X, d)) == run((0, 0), low(Y, d + 2 * j)), "same memory state at the cut"
    assert entry(X, 12 * h + 50) == 12 * h - 2, "entry time"
    return a, b, j, r, s


def main():
    for k in range(13):
        h = k + 22
        X = int("212" + "012" * h, 4); assert X == Z(h, 0)
        Y = X
        for _ in range(12): Y = F(Y)
        assert Y == int("212" + "012" * (h - 1) + "1212", 4)
        assert X >> 8 == Y >> 10 and X.bit_length() == 6 * h + 6
        q8 = q10 = 0
        for i in range(8): q8 = T[q8, (X >> i) & 1][0]
        for i in range(10): q10 = T[q10, (Y >> i) & 1][0]
        assert q8 == q10 == 0
        assert entry(X, 12 * h + 50) == 12 * h - 2 and 12 * h - 2 - k > max(255, 6 * h + 6)
    print("three-state case holds for k = 0..12")
    rng = random.Random(11); seen = []
    for trial in range(60):
        seen.append(test(rng.randrange(2, 8), rng))
    print("60 random memories of 2 to 7 states: all four claims hold")
    cnt = [test(n, rng, counter=True) for n in range(2, 16)]
    print("counters of ones modulo 2..15: all four claims hold; (a, b, j) =", [v[:3] for v in cnt])
    print("largest j: %d; distinct (a, b) pairs: %d; cases with a != b: %d"
          % (max(v[2] for v in seen), len({v[:2] for v in seen}), sum(v[0] != v[1] for v in seen)))


if __name__ == "__main__":
    main()
