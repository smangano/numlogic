"""Check the zero-residue construction with literal switched integer steps.

Run from the repository root with python3 -B claude/machines/switch_zero.py.
"""

from switch_cycles import tick
from switch_paths import shortcut


def walk(k, controls):
    """Record both low residues per pair and check the first-tick guard."""
    Q = 1 << k
    low = 0
    residues = []
    for a in map(int, controls):
        assert a in (0, 1)
        assert a or low % 2 == 0 or 3*low + 1 < 2*Q
        mid = (shortcut(low) + a*(Q//2)) % Q
        residues.extend((low, mid))
        low = shortcut(mid) % Q
    assert low == 0
    return residues


def check_negative(k):
    r = k//2
    assert walk(k, "0") == [0, 0]
    rows = walk(k, "1"*(r+1))
    assert rows[-2] == (1 << k)//3
    assert not any(x & 1 for x in rows[:-2])
    assert [x & 1 for x in rows[-2:]] == ([1, 0] if k % 2 == 0 else [0, 1])


def blocks(k, positive, m):
    """Turn a positive return into two balanced blocks of m pairs each."""
    r = k//2
    t = sum(x & 1 for x in walk(k, positive))
    u = t - len(positive)
    assert u > 0 and m > 0 and m & (m-1) == 0
    n, j = divmod(m, t)
    spare = n*u - r*j
    assert spare >= 1
    rest = positive*n + "1"*((r+1)*j) + "0"*(spare-1)
    left, right = "0"+rest, rest+"0"
    parities = [bytes(x & 1 for x in walk(k, block)) for block in (left, right)]
    assert all(len(w) == 2*m and sum(w) == m for w in parities)
    assert parities[0] != parities[1]
    return left, right


def replay(k, left, right):
    """Solve the cyclic high part and check all ticks and exact period."""
    controls = left + right
    rows = walk(k, controls)
    # Compose z*A' = (1+z)^e*A + E over F_2, with polynomials as bitsets.
    # The total multiplier plus z^s is one since e sums to s, a power of two.
    A = 0
    for i, a in enumerate(map(int, controls)):
        low, mid = rows[2*i:2*i+2]
        p, q = low & 1, mid & 1
        delta = int(q and 3*mid + 1 >= (2 << k))
        for _ in range(p+q):
            A ^= A << 1
        A ^= (a << i) ^ (((a*q) ^ delta) << (i+1))
    x = start = sum(1 << (k+2*j) for j in range(A.bit_length()) if A >> j & 1)
    for i, low in enumerate(rows):
        assert x > 0 and x % (1 << k) == low
        assert i == 0 or x != start
        if i % 2 == 0:
            assert (x >> k) & 1 == int(controls[i//2])
        x = tick(x, k)
    assert x == start
    print(f"k={k}, distinct blocks of {len(left)} pairs, "
          f"least period {len(rows)}, seed width {start.bit_length()} bits")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that the checks are active")
    widths = [*range(5, 33), 127, 128, 1023, 1024, 4095, 4096]
    for k in widths:
        check_negative(k)
    print(f"Both negative returns checked at {len(widths)} widths through {max(widths)}")
    p5 = "1010001010101101"
    p8 = "101101010000100010010101"
    for k, controls in [(5, p5), (8, p8)]:
        weight = sum(x & 1 for x in walk(k, controls)) - len(controls)
        assert weight == 1
        print(f"k={k}, positive return {controls}, weight +{weight}")
    replay(5, *blocks(5, p5, 256))
    # Append a second positive return at k=8 for a small literal replay.
    # They give 63 odds in 56 pairs. Add five ones as controls for one
    # more odd tick and three spare 00 pairs to reach 64 pairs.
    extra = "10111000011011000000100010010101"
    assert sum(x & 1 for x in walk(8, extra)) == 38
    replay(8, *blocks(8, p8+extra, 64))
