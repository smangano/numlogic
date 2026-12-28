"""Finite checks in notes/11286-power-cycles.md. No external packages."""

from collections import Counter

TABLE = tuple(divmod(11286 // 6**i % 6, 2) for i in range(6))


def scan(x, q=0):
    y = i = 0
    while x or q:
        q, a = TABLE[2*q + (x & 1)]
        y |= a << i
        i += 1
        x >>= 1
    return y


def decode(y, start):
    """Inverse of the indicated raw scan on its image, verified by replay."""
    assert y.bit_count() % 2 == start
    q = start
    x = 0
    for i in range(y.bit_length()):
        bit = ((y >> i) & 1) ^ TABLE[2*q][1]
        q, out = TABLE[2*q+bit]
        assert out == (y >> i) & 1
        x |= bit << i
    assert q == 0 and scan(x, start) == y
    return x


def block_checks():
    width = 2
    z = 1
    sizes, weights, blocks = [], [], []
    for m in range(11):
        sizes.append(width)
        weights.append(z.bit_count())
        blocks.append(z)
        if m == 10:
            break
        if z.bit_count() % 2:
            z |= z << width
            width *= 2
        z = decode(z, 0)
    print("widths", sizes)
    print("weights", weights)
    assert sizes == [2, 4, 8, 16, 16, 16, 32, 64, 128, 256, 256]
    assert weights == [1, 3, 5, 8, 6, 7, 13, 27, 59, 128, 130]

    # For each of the 64 cases, stop on the first even weight.
    for r in range(4, 8):
        N = sizes[r+1]
        assert N == 2**r
        counts = Counter()
        for d in range(1, 32, 2):
            x = sum(blocks[r+1] << (i*N) for i in range(d)) << (r+1)
            for depth in range(5):
                if x.bit_count() % 2 == 0:
                    counts[depth] += 1
                    break
                x = decode(x, 1)
            else:
                raise AssertionError((r, d))
        assert sum(counts.values()) == 16 and max(counts) == 8-r
        print("r", r, "number of B inverses", dict(sorted(counts.items())))


def inverse_r(x):
    """The inverse of R flips the bit immediately above each disjoint low-first 11."""
    y, i = x, 0
    while x:
        if x & 3 == 3:
            y ^= 4 << i
            x >>= 2
            i += 2
        else:
            x >>= 1
            i += 1
    return y


def escaping_block(x):
    while x:
        if x & 3 == 3:
            if x & 8:
                return True
            x >>= 4
        else:
            x >>= 1
    return False


def examples():
    b = 0
    powers = []
    for _ in range(8):
        b = scan(b, 1)
        powers.append(b)
    assert powers == [1, 4, 13, 8, 25, 76, 229, 176]
    for path in ([8, 12, 18, 27, 8],
                 [30, 29, 11, 16, 24, 36, 54, 17, 25, 37, 55, 74]):
        assert all(scan(x) >> 1 == y for x, y in zip(path, path[1:]))
    for seed, period in ((4885336390188373, 8), (145594580, 16)):
        x = seed
        for t in range(period):
            assert (x == seed) == (t == 0) and escaping_block(x)
            y = scan(x) >> 1
            # Construct inverse Gray by prefix XOR from the high end.
            r = 0
            bits = y
            while bits:
                r ^= bits
                bits >>= 1
            assert inverse_r(r) == x
            x = y
        assert x == seed
        print("cycle", seed, "all", period, "rows pass the R escape test")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all checks are enabled.")
    examples()
    block_checks()
