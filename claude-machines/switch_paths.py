"""Check the low-bit witnesses in paper/switch-paths.md and replay integer cycles.

Run from the repository root with python3 -B claude-machines/switch_paths.py.
"""

from switch_cycles import tick


# One bit at the start of each pair, in chronological order.
WITNESS = {
    5: "100100",
    6: "1101",
    7: "111111100000",
    8: "101001111",
    9: "110001111000000",
    10: "11111110",
    11: "1100001100111100",
    12: "10100110010110",
    13: "110000010100000",
    14: "11111111",
    15: "1010000000011101000",
    16: "110110111110011100",
    17: "11001100001010111000",
}


def shortcut(x):
    return (3*x + 1)//2 if x % 2 else x//2


def path(k, controls):
    """Return low residues and each pair's linear exponent and constant."""
    Q = 1 << k
    low = 1
    residues, terms = [], []
    for a in map(int, controls):
        p = low % 2
        assert a in (0, 1)
        assert a or not p or 3*low+1 < 2*Q
        mid = (shortcut(low) + a*(Q//2)) % Q
        q = mid % 2
        delta = int(q and 3*mid+1 >= 2*Q)
        residues.extend((low, mid))
        # E(z) = a(1 + qz) + delta*z over F_2.
        terms.append((p+q, a | (((a*q) ^ delta) << 1)))
        low = shortcut(mid) % Q
    assert low == 1
    assert sum(e for e, _ in terms) == len(controls)
    assert any(x % 2 != 1-i % 2 for i, x in enumerate(residues))
    return residues, terms


def replay(k, controls):
    """Construct a closed high polynomial, then test the literal switch."""
    s = len(controls)
    assert s and s & (s-1) == 0
    residues, terms = path(k, controls)
    A = 0
    for i, (e, E) in enumerate(terms):
        for _ in range(e):
            A ^= A << 1
        A ^= E << i
    packed = sum(1 << (2*j) for j in range(A.bit_length()) if A >> j & 1)
    x = start = 1 + (packed << k)
    for i, r in enumerate(residues):
        assert x > 0 and x % (1 << k) == r
        if i % 2 == 0:
            assert x >> k & 1 == int(controls[i//2])
        assert i == 0 or x != start
        x = tick(x, k)
    assert x == start
    return start


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that the checks are active")
    assert set(WITNESS) == set(range(5, 18))
    assert replay(6, "1101") == 5185
    for k, controls in WITNESS.items():
        path(k, controls)
        block = controls.ljust(32, "0")
        for b in (2, 4, 8):
            empty = "0"*32
            total = 0
            for mask in range(1 << b):
                if mask >> (b//2) == (mask & ((1 << (b//2))-1)):
                    continue
                replay(k, "".join(block if mask >> i & 1 else empty for i in range(b)))
                total += 1
            assert total == 2**b - 2**(b//2)
        print(f"k={k:2}, witness length {len(controls):2} pairs, periods 128, 256, 512 passed")
