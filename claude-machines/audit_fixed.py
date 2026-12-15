"""Recover candidate residues and replay both width-dependent moves."""

import sys


def T(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def ordinary(x, k):
    for _ in range(k):
        x = T(x)
    return x


def forced(x, Q):
    return x % 2 and 3 * x + 1 >= 2 * Q


def survives(x, k):
    """The two-part survival test for a given encounter."""
    Q = 1 << k
    a = ordinary(x, k) % 2
    y = T((T(x) + a * (Q // 2)) % Q) % Q
    return forced(y, Q) and not ordinary(y, k) % 2


def walk(x, k, mode):
    Q = 1 << k
    words = []
    for i in range(k // 2 - (mode == "B")):
        a = ordinary(x, k) % 2
        if i == 0 and mode == "B":
            a = 1 - a
        if forced(x, Q):
            a = 1
        y = (T(x) + a * (Q // 2)) % Q
        words += [x % 2, y % 2]
        x = T(y) % Q
    return x, words


def recover(mode, S, n, h):
    """Reconstruct the only possible candidate from the reduced recurrence."""
    B = mode == "B"
    D = (4 if B else 1) * 3**S
    H = h
    words = []
    for i in range(n):
        if i == 1:
            a = T(T(h)) % 2 if B else 1
            c = (a and h > D // 3 + 1) if B else 1
            v = h + (a - 2 * c) * (D // 3)
        else:
            a = T(T(h)) % 2 if B else h % 2
            if B and i == 0:
                a = 1 - a
            v = h + a * D
        words += [v % 2, T(v) % 2]
        h = T(T(v))
        if words[-1] and h > D + 2:
            h -= D
    assert h == H and sum(words) == S
    b = 0
    for j, p in enumerate(words):
        if p:
            b = 3 * b + (1 << j)
    x, rem = divmod((H << (2 * n)) - b, 3**S)
    assert rem == 0
    return x, words


def audit(mode, S, n, h):
    assert mode in ("A", "B")
    k = 2 * (n + (mode == "B"))
    x, words = recover(mode, S, n, h)
    assert k >= 6 and 0 <= x < (1 << k)
    assert ordinary(x, 2 * n) == h
    assert survives(x, k)
    xA, wordsA = walk(x, k, "A")
    xB, wordsB = walk(x, k, "B")
    assert wordsA[::2] == [0, 1] + [0] * (k // 2 - 2)
    assert ((xB, wordsB) if mode == "B" else (xA, wordsA)) == (x, words)
    other = xA if mode == "B" else xB
    if survives(other, k):
        for letter in ("A", "B"):
            next_x, _ = walk(other, k, letter)
            assert not survives(next_x, k)
    print(mode, S, n, k, h, x, other, "survives" if survives(other, k) else "fails")
    return mode, k, x


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the replay assertions")
    seen = set()
    for line in sys.stdin:
        mode, *nums = line.split()
        key = audit(mode, *map(int, nums))
        assert key not in seen
        seen.add(key)
