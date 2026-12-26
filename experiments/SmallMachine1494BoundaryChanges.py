"""Local checks for notes/1494-boundary-changes.md. No cycle search."""
from itertools import product

from SmallMachine1494Pairs import TABLE, scan
from SmallMachine1494Period96 import source
from SmallMachine1494PeriodicCuts import inputs, interface


def check_decoder():
    for q, x, y in product(range(3), range(2), range(2)):
        after, _ = TABLE[q][x]
        _, z = TABLE[after][y]
        assert after == (0 if y == z else 2-x)
    print("All 12 triples of entering state and two input bits pass")


def compare(parent, child, d, h):
    """Count upward moves from (d,h) to equal rows and to equal boundaries."""
    assert len(child) == 2 * len(parent)
    rows = parent * 2
    k = max(((x >> d) ^ (y >> h)).bit_length() for x, y in zip(rows, child))
    assert k > 0
    a, s = interface(rows, d+k)
    b, t = interface(child, h+k)
    assert a == b and s != t
    assert interface(rows, d+k+1) == interface(child, h+k+1)
    changed = [i for i, (x, y) in enumerate(zip(rows, child))
               if (x >> (d+k-1)) != (y >> (h+k-1))]
    # The preceding emission supplies the highest changed bit, including at phase 0.
    assert changed == [i for i in range(len(child)) if s[i-1][1] != t[i-1][1]]
    for i in changed:
        assert a[i-1] % 2 == 0 and {s[i-1], t[i-1]} == {(0, 0), (2, 1)}
    return k, changed


def isolated_flips(rows, depth):
    """Change one low bit in the upper rows over two laps. No low block imposed."""
    high = interface(rows, depth)[0] * 2
    for i in range(len(rows)):  # second-lap flips are rotations
        changed = high[i] ^ 1
        # Only the tick into this phase and the tick out of it can have changed.
        if (any(scan(q, high[i-1]) >> 1 == changed for q in range(3)) and
                any(scan(q, changed) >> 1 == high[i+1] for q in range(3))):
            yield i


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O to enable verification")
    check_decoder()
    cycles, D = inputs(), source()
    assert compare(cycles['P05'], cycles['C01'], 18, 36) == (1, [14])
    assert compare(cycles['P05'], cycles['C02'], 7, 47) == (1, [4])
    assert compare(cycles['C16'], D, 14, 26) == (1, [9])
    print("C01, C02 and D each require two moves at the indicated cuts")
    phases = list(isolated_flips(D, 39))
    assert phases == [0, 5, 7, 16, 17, 18, 22, 24, 29, 31, 40, 41, 42, 46]
    print("D, cut 39, locally compatible single flips modulo 48:", phases)
