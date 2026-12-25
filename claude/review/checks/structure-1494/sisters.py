"""The growth ceiling of table 1494 also holds for tables 14031 and 18015.

    python3 -B sisters.py            about 20 s

(1) 14031 and 18015 are the rule of 1494 with the scan started in another state: found by trying the six renamings
    of the three states.  (2) Lemma 1 and Theorem 3 of notes/1494-speed.md never use the state in which the scan
    starts at the bottom of the row (the free model lets the scan arrive in any state), so
    w_t <= max(w_0, 143) + 11 + t/6 holds for all three tables.  A random test on wide rows as a sanity check.
"""
import os, sys, random
from itertools import permutations
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "machines"))
from show import dec

BASE = dec(1494, 3)

def renaming(code):
    T = dec(code, 3)
    for p in permutations(range(3)):                 # p[q] = name in `code` of state q of 1494
        if all(T[p[q], b] == (p[BASE[q, b][0]], BASE[q, b][1]) for q in range(3) for b in (0, 1)):
            return p
    return None

def tick(T, x):
    q, y, i = 0, 0, 0
    n = x.bit_length()
    while i < n + 3:
        q, o = T[q, (x >> i) & 1]
        y |= o << i
        i += 1
    return y >> 1

if __name__ == "__main__":
    for code in (14031, 18015):
        p = renaming(code)
        assert p is not None, code
        start = p.index(0)                           # the state of 1494 that `code` starts in
        print(f"table {code} is table 1494 with states renamed {p}: its scan starts in state {'ABC'[start]} of 1494")
    rnd = random.Random(5)
    for code in (1494, 14031, 18015):
        T = dec(code, 3)
        worst = -10 ** 9
        for _ in range(300):
            n = rnd.randint(143, 220)
            x = rnd.getrandbits(n - 1) | (1 << (n - 1))
            w0 = n
            for t in range(1, 401):
                x = tick(T, x)
                worst = max(worst, x.bit_length() - (max(w0, 143) + 11 + t / 6))
        assert worst <= 0, (code, worst)
        print(f"table {code}: 300 random rows of 143 to 220 bits, 400 ticks: largest w_t - (max(w_0,143) + 11 + t/6) = {worst:.2f}")
