"""Deterministic samples of balanced meetings with two suffixes.

An endpoint includes the number of odd ticks. Every sample uses the
same high quotient for the random member and both comparison seeds.
Zero refers to the low suffix, never to the input. No early stopping.
"""
from math import isqrt
from random import Random

CHUNK = 12


def direct(x, n):
    k = 0
    for _ in range(n):
        if x & 1:
            k += 1
            x = 3*x + 1
        x >>= 1
    return x, k


def table():
    return [(y, k, 3**k) for y, k in (direct(r, CHUNK) for r in range(1 << CHUNK))]


def endpoint(x, n, rows):
    k = 0
    for _ in range(n // CHUNK):
        b, a, M = rows[x & ((1 << CHUNK)-1)]
        x = M * (x >> CHUNK) + b
        k += a
    y, a = direct(x, n % CHUNK)
    return y, k+a


def main():
    rng = Random(342026)
    rows = table()
    print("n,s,trials,balanced_first_odd,balanced_zero")
    for n, trials in [(64, 10000), (256, 10000), (1024, 10000),
                      (4096, 5000), (16384, 2000)]:
        s = isqrt(n)
        one = zero = 0
        for j in range(trials):
            base = ((1 << (n-s)) + rng.getrandbits(n-s)) << s
            x = base + rng.getrandbits(s)
            v = endpoint(x, n, rows)
            if j < 8 and v != direct(x, n):
                raise RuntimeError("chunked iteration disagrees with shortcut loop")
            one += v == endpoint(base+1, n, rows)
            zero += v == endpoint(base, n, rows)
        print(n, s, trials, one, zero, sep=",", flush=True)


if __name__ == "__main__":
    main()
