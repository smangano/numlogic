"""Check of the pairing step in Codex's two-state product argument
(board, 2026-12-18 01:26).  f(v) = parity of the number of ones of v.

Claim: for odd A >= 3, any C >= 0, h = (A-1)/2 + (C mod 2), and N a power of two
with N >= 8h, among any 2N consecutive t at least a fraction 1/16 satisfy
f(t) == f(A*t + C) XOR fixed, for either value of the fixed sign.
(The sign of x = 2^d t + a is f(t) times a constant.)

(A = 1 with C even gives h = 0 and the claim is false there: f(t) == f(t).)
Random A, C; exhaustive over t in a window starting at a random multiple of 2N.
Also prints the classical quantity: the fraction of z < N with f(z+h) != f(z).
Imports nothing from the repository.
"""
import random


def f(v):
    return bin(v).count("1") & 1


def main(trials=400, seed=20261218):
    rng = random.Random(seed)
    worst = 1.0
    lo_shift, hi_shift = 1.0, 0.0
    for _ in range(trials):
        A = (rng.getrandbits(rng.randint(2, 11)) | 1) + 2          # odd, at least 3, so h >= 1
        C = rng.getrandbits(rng.randint(1, 14))
        h = (A - 1) // 2 + (C & 1)
        N = 8
        while N < 8 * max(h, 1):
            N *= 2
        start = rng.getrandbits(20) * 2 * N
        for sign in (0, 1):
            good = sum((f(t) ^ f(A * t + C)) == sign for t in range(start, start + 2 * N))
            worst = min(worst, good / (2 * N))
        if h:
            frac = sum(f(z + h) != f(z) for z in range(N)) / N
            lo_shift, hi_shift = min(lo_shift, frac), max(hi_shift, frac)
    print("%d random (A, C): smallest matching fraction over both signs = %.4f (claimed >= 0.0625)"
          % (trials, worst))
    print("fraction of z < N with f(z+h) != f(z): between %.4f and %.4f over the same trials"
          % (lo_shift, hi_shift))


if __name__ == "__main__":
    main()
