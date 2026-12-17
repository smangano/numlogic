"""Compare numerical and lookahead failures at a common n-tick horizon.

Run python3 -B paper/check-lookahead-clock.py. The cutoff is 1. No truncation.
All n-bit seeds (top bit set) are included. The optional extra clock is
n + width(T^n x), the end of the last rank window.
"""


def tick(x, sign):
    return (3*x + sign)//2 if x & 1 else x//2


def rank(x, sign):
    best = (x, 0)
    for i in range(1, x.bit_length()+1):
        x = tick(x, sign)
        best = min(best, (x, i))
    return best


def direct_miss(x, sign):
    start = rank(x, sign)
    for _ in range(x.bit_length()):
        x = tick(x, sign)
        if x <= 1 or rank(x, sign) < start:
            return False
    return True


def clocks(x, n, sign):
    """Return survival through n, 2n and n + width(T^n x)."""
    y = x
    for _ in range(n):
        y = tick(y, sign)
        if y < x:
            return 0, 0, 0
    extra = y.bit_length()
    assert extra >= n
    for i in range(extra):
        y = tick(y, sign)
        if y < x:
            return 1, int(i >= n), 0
    return 1, 1, 1


def counts(n, sign):
    first = double = look = 0
    for x in range(1 << (n-1), 1 << n):
        a, b, c = clocks(x, n, sign)
        if n <= 12:
            assert direct_miss(x, sign) == c
        first += a
        double += b
        look += c
    return first, double, look


if __name__ == "__main__":
    print("width sign numerical double lookahead")
    for width in range(2, 21):
        for s in (1, -1):
            print(width, s, *counts(width, s))
