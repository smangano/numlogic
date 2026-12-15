"""Replay candidates emitted by switch_fixed_odd.cpp using the actual pair graph."""
import sys
from audit_single import Graph
from switch_single import parity, T


def replay(line):
    move, count, pairs, look, digits = line.split()
    n, h, s = int(pairs), int(look), int(count)
    alt = int(move == "B")
    assert move in ("A", "B") and n == len(digits)
    assert digits[0] == "1" and digits.count("1")+1 == s
    g = Graph(2*n + (1 if alt else -1))
    # Ordinary parity word, beginning at the encounter middle.
    word = [bit for i, p in enumerate(digits) for bit in (int(i == 0), int(p))]
    c = 0
    for i, b in enumerate(word):
        c = 3**b*c+(b << i)
    middle, rem = divmod(4**n*h-c, 3**s)
    if rem or not 0 <= middle < g.Q:
        return None
    if parity(middle, 2*n) != (word, h):
        return None
    x = T(middle) % g.Q
    for _ in range(n-1):
        x = g.pair(x, max(g.guard(x), g.read(x)[1]))
    if not g.encounter(x) or g.guard(x) or not g.survives(x):
        return None
    if (T(x)+(g.read(x)[1] ^ alt)*(g.Q//2)) % g.Q != middle:
        return None
    if g.move(x, alt) != x:
        return None
    other = g.move(x, 1-alt)
    survives = g.survives(other)
    if g.k == 67 and x == 2961864581021047958:
        assert other == 11845674966493524422 and survives
        assert not any(g.survives(g.move(other, a)) for a in (0, 1))
        assert [sum(parity(t, g.k)[0][1:]) for t in (x, other)] == [20, 18]
    return move, s, g.k, h, x, survives


if __name__ == "__main__":
    total = 0
    fixed = set()
    for line in sys.stdin:
        total += 1
        result = replay(line)
        if result is not None:
            fixed.add(result)
    for result in sorted(fixed):
        print(*result)
    print(f"{total} candidates, {len(fixed)} fixed encounters")
