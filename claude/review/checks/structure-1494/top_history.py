"""The top of a row determines its recent moves (Section 7.1 of notes/1494-structure.md).

back_moves(top) reads the moves INTO a row, most recent first, from its top bits alone.
Modes:
  python3 -B top_history.py            random test: 3000 rows of 40 to 400 bits, three random ancestor chains each
  python3 -B top_history.py all M T    every row of M bits against all 2^T ancestors of depth T
"""
import random, sys
from scan import F, Sinv

def back_moves(top):
    """top: bits of a row from the top down (top[0] == 1); nothing is assumed about the bits below.
    Returns the moves into this row, most recent first, as far as the given bits determine them.
    Rule: the move into a row is G exactly when its top run of ones has length 0 mod 3; the previous row is
    obtained by flipping every cell whose run of ones directly below it has length not 0 mod 3."""
    cur = list(top); moves = []
    while cur:
        L = 0
        while L < len(cur) and cur[L] == 1: L += 1
        if L == len(cur): break                      # the top run is not closed by a known zero
        z = max(i for i, b in enumerate(cur) if b == 0)   # lowest known zero: nothing below it is used
        img = []
        for d in range(z):
            r = 0; k = d + 1
            while cur[k] == 1: r += 1; k += 1
            img.append(cur[d] ^ (1 if r % 3 else 0))
        if L % 3:
            moves.append('S'); cur = [1] + img       # the previous row was two bits wider
        else:
            assert img[0] == 0 and img[1] == 0 and img[2] == 1
            moves.append('G'); cur = img[2:]         # the previous row was one bit narrower
    return moves

def random_test(trials=3000, seed=5):
    rng = random.Random(seed); checked = 0; longest = 0
    for _ in range(trials):
        n = rng.randrange(40, 400)
        y = rng.getrandbits(n) | (1 << (n - 1))
        K = rng.randrange(8, min(n, 120))
        mv = back_moves([(y >> (n - 1 - i)) & 1 for i in range(K)])
        for _ in range(3):
            x = y
            for m in mv:
                p = Sinv(2 * x + rng.getrandbits(1))
                assert F(p) == x
                assert ('G' if x.bit_length() > p.bit_length() else 'S') == m
                x = p
            checked += len(mv)
        longest = max(longest, len(mv))
    print("checked", checked, "ancestor moves on", trials, "random rows; longest history read from a top:", longest)

def exhaustive(m, T):
    wrong = und = split = 0
    for y in range(1 << (m - 1), 1 << m):
        mv = back_moves([(y >> (m - 1 - i)) & 1 for i in range(m)])
        hist = set()
        for par in range(1 << T):
            x = y; h = []
            for j in range(T):
                p = Sinv(2 * x + ((par >> j) & 1))
                h.append('G' if x.bit_length() > p.bit_length() else 'S'); x = p
            hist.add(''.join(h))
        split += len(hist) > 1
        if len(mv) >= T: wrong += hist != {''.join(mv[:T])}
        else: und += 1
    print(f"rows of {m} bits, depth {T}: {1 << (m - 1)} rows, top decides {(1 << (m - 1)) - und}, wrong {wrong}; "
          f"ancestors disagree on {split} rows, all among the {und} undecided")
    assert wrong == 0 and split <= und

if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "all": exhaustive(int(sys.argv[2]), int(sys.argv[3]))
    else: random_test()
