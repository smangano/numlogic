"""Independent checks for PR 47 (13814, board 2026-12-23 02:27 UTC)."""
import random, sys
sys.path.insert(0, "claude/machines")
from show import dec, step

T = dec(13814, 3)
F = lambda x: step(T, 3, x)


def F6(x):
    for _ in range(6): x = F(x)
    return x


def C(w):
    """Raw scan from state 2, no deletion."""
    q, v, i = 2, 0, 0
    n = w.bit_length() + 30
    for i in range(n):
        q, o = T[q, (w >> i) & 1]; v |= o << i
    return v


def C6(w):
    for _ in range(6): w = C(w)
    return w

N = 1 << 19
print("8 | x, 128 not | x, F^6(x) even:", sum(1 for x in range(8, N, 8) if x % 128 and F6(x) % 2 == 0))
print("positive 8 | x with F^6(x) = x, below 2^22:", sum(1 for x in range(8, 1 << 22, 8) if F6(x) == x))
print("F^6(64u) != C^6(u):", sum(1 for u in range(1 << 12) if F6(64 * u) != C6(u)),
      "| C(2v) != 2C(v):", sum(1 for v in range(1 << 14) if C(2 * v) != 2 * C(v)),
      "| F^6(128u) != 2 F^6(64u):", sum(1 for u in range(1 << 13) if F6(128 * u) != 2 * F6(64 * u)))
print("F^6(0) =", F6(0), "| orbit of 0:", [0, F(0), F(F(0))])

# the n+1 question, exhaustive
print("n | x below 2^n with F^(n+1)(x) positive and divisible by 8 | same at tick n")
cur = list(range(1 << 20)); hist = {}
for t in range(1, 22):
    cur = [F(x) for x in cur]
    for n in (t - 1, t):
        if 1 <= n <= 20:
            hist[n, t] = sum(1 for y in cur[:1 << n] if y and y % 8 == 0)
for n in range(1, 21):
    print(n, hist[n, n + 1], hist[n, n])

# periods of cycles from wide random seeds
random.seed(13814)
per = {}
for n in (24, 32, 48, 64, 96):
    for _ in range(300):
        x = random.getrandbits(n) | 1 << (n - 1); seen = {}; t = 0
        while x not in seen: seen[x] = t; x = F(x); t += 1
        p = t - seen[x]; per[p] = per.get(p, 0) + 1
print("cycle periods from 1,500 random seeds of 24 to 96 bits:", per)
