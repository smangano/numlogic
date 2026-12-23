"""More numerical tests of the defect-free argument for 13814 (un-parsed remainder, ticks only)."""
import random, sys
from srs import F, Q, V, W, LONG, word
from lodd import encode, decode
from lemmas import crystal

def clen(i, u):
    """Number of low cells of u that agree with the W crystal at phase i."""
    n = u.bit_length(); c = crystal(i, n + 10); d = (u ^ c) & ((1 << n) - 1)
    return n if d == 0 else (d & -d).bit_length() - 1

random.seed(5)
# B': crystal length grows by at least 1 per tick in the remainder frame (2 lab cells), until 3 cells below the top
bad = 0; n = 0
for _ in range(4000):
    i = random.randrange(6); J = random.randrange(10, 80)
    z = [random.randrange(2) for _ in range(J)]; top = random.choice('eo')
    u = decode(i, z, top)
    for t in range(3 * J):
        c0 = clen(i, u); w0 = u.bit_length()
        u2 = F(u ^ Q[i]); i2 = (i + 1) % 6
        if u2.bit_length() < 6: break
        c1 = clen(i2, u2); w1 = u2.bit_length()
        n += 1
        if c1 < min(c0 + 1, w1 - 3): bad += 1
        assert encode(i2, u2) is not None
        i, u = i2, u2
print(f"B': crystal part grows by 1 cell per tick up to 3 below the top: {n} checks, {bad} failures")

# D: longest run of consecutive width+1 ticks (un-parsed) versus the width at its start
worst = -99; n = 0
for _ in range(20000):
    i = random.randrange(6); J = random.randrange(3, 60)
    z = [random.randrange(2) for _ in range(J)]; top = random.choice('eo')
    u = decode(i, z, top); streak = 0; w_start = u.bit_length()
    for t in range(4 * J + 40):
        w0 = u.bit_length(); u = F(u ^ Q[i]); i = (i + 1) % 6; w1 = u.bit_length()
        if w1 == w0 + 1:
            if streak == 0: w_start = w0
            streak += 1; worst = max(worst, streak - w_start)
        else: streak = 0
        if w1 < 4: break
    n += 1
print(f"D: over {n} random defect-free tapes, max (growth streak length - width at its start) = {worst}")
# structured candidates for long streaks: crystal clocks and runs
worst2 = -99
for i in range(6):
    for k in range(5, 200):
        for tail in (0b1, 0b101, 0b1011, 0b10111, 0b1101):
            u = crystal(i, k) | (tail << k)
            if encode(i, u) is None: continue
            ii, uu = i, u; streak = 0; ws = uu.bit_length()
            for t in range(3 * k + 60):
                w0 = uu.bit_length(); uu = F(uu ^ Q[ii]); ii = (ii + 1) % 6; w1 = uu.bit_length()
                if w1 == w0 + 1:
                    if streak == 0: ws = w0
                    streak += 1; worst2 = max(worst2, streak - ws)
                else: streak = 0
print(f"D on crystal-plus-tail tapes: max (streak - width at start) = {worst2}")
