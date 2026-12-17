"""Compare numerical and lookahead failures at a common n-tick horizon.

Run python3 -B paper/check-lookahead-clock.py. The cutoff is 1. No truncation.
All n-bit seeds (top bit set) are included. Each rank scans b(width) ticks.
The last window ends at n + b(width(T^n x)). The default is b(w) = w.
"""
from math import isqrt


def full(w):
    return w


def linear(w):
    return (341*w + 658)//659


def tick(x, sign):
    return (3*x + sign)//2 if x & 1 else x//2


def rank(x, sign, budget=full):
    best = (x, 0)
    for i in range(1, budget(x.bit_length())+1):
        x = tick(x, sign)
        best = min(best, (x, i))
    return best


def direct_miss(x, sign, budget=full):
    start = rank(x, sign, budget)
    for _ in range(x.bit_length()):
        x = tick(x, sign)
        if x <= 1 or rank(x, sign, budget) < start:
            return False
    return True


def clocks(x, n, sign):
    """Count safe ticks once for all the windows."""
    y = x
    for _ in range(n):
        y = tick(y, sign)
        if y < x:
            return 0, 0, 0, 0, 0
    extra = y.bit_length()
    assert extra >= n
    safe = 0
    for _ in range(extra):
        y = tick(y, sign)
        if y < x:
            break
        safe += 1
    return 1, safe >= n, safe >= extra, safe >= isqrt(extra), safe >= linear(extra)


def counts(n, sign):
    first = double = look = root = proportional = 0
    for x in range(1 << (n-1), 1 << n):
        a, b, c, d, e = clocks(x, n, sign)
        if n <= 12:
            assert direct_miss(x, sign) == c
            assert direct_miss(x, sign, isqrt) == d
            assert direct_miss(x, sign, linear) == e
        first += a
        double += b
        look += c
        root += d
        proportional += e
    return first, double, look, root, proportional


if __name__ == "__main__":
    print("width sign numerical double lookahead isqrt ceil_341_over_659")
    for width in range(2, 21):
        for s in (1, -1):
            print(width, s, *counts(width, s))
