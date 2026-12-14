"""Independent check of the event map against plain Collatz iteration.

For every n = 3 mod 4 below the limit: iterate the Syracuse map directly, count
the odd iterates until the first one that is 5 mod 8, and read off the blocks
7^(u-1) 3 1^b.  Compare with the closed-form event map used by reentry58.cpp.
Also prints the chain-length histogram for comparison with chunk output.
"""
import sys
from collections import Counter


def v2(x):
    return (x & -x).bit_length() - 1


def events_formula(n):
    out = []
    while True:
        j = v2(n + 1); q = (n + 1) >> j; u = j - 1
        t = 3 ** u * q - 1; e = v2(t)
        if e & 1:
            return out, (u, e)
        b = e // 2; w = t >> e
        n = 2 * 3 ** b * w + 1
        out.append((u, b, n))


def events_direct(n):
    """Blocks of odd residues mod 8 along the true orbit, up to the first 5 mod 8."""
    out = []
    while True:
        sevens = threes = ones = 0
        x = n
        while x % 8 == 7:
            sevens += 1; x = (3 * x + 1) // 2
        assert x % 8 == 3, (n, x)
        threes = 1; x = (3 * x + 1) // 2
        assert x % 2 == 1
        while x % 8 == 1:
            ones += 1; y = 3 * x + 1; x = y >> v2(y)
        if x % 8 == 5:
            return out, sevens + threes, ones
        assert x % 4 == 3
        out.append((sevens + threes, ones, x))
        n = x


def main():
    lim = int(sys.argv[1]) if len(sys.argv) > 1 else 1 << 18
    hist = Counter()
    for n in range(3, lim, 4):
        a, last = events_formula(n)
        d, u_last, ones_last = events_direct(n)
        assert a == d, (n, a, d)
        assert last[0] == u_last, (n, last, u_last)
        # on a hit, e odd: the run of ones has length (e-1)/2 before the 5 mod 8
        assert (last[1] - 1) // 2 == ones_last, (n, last, ones_last)
        hist[len(a)] += 1
    print("formula agrees with direct iteration for all n = 3 mod 4 below", lim)
    for k in sorted(hist):
        print("K", k, hist[k])


main()
