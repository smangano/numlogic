"""Exact finite checks for iterate-routing.md. Python 3, no dependencies."""


def tick(x):
    return (3*x + 1)//2 if x & 1 else x//2


def gray(x):
    return x ^ (x >> 1) if x & 1 else x//2


def alternative(x):
    if not x & 1:
        return x//2
    return (x >> 1) ^ (2 * (x & ~(x >> 1)))


def run(f, x, t):
    for _ in range(t):
        x = f(x)
    return x


def parity(x, n):
    p = 0
    for i in range(n):
        p |= (x & 1) << i
        x = tick(x)
    return p


def spread(x):
    return sum(((x >> j) & 1) << (2*j) for j in range(x.bit_length()))


def mask(n):
    return (1 << n) - 1


def reverse(x, n):
    return int(f"{x:0{n}b}"[::-1], 2)


def check_monomials(permutation):
    """Pull back every squarefree monomial, then use the Boolean Mobius transform."""
    n = len(permutation)
    assert sorted(permutation) == list(range(n))
    for subset in range(n):
        a = [int(z & subset == subset) for z in permutation]
        for i in range(n.bit_length() - 1):
            for j in range(n):
                if j & (1 << i):
                    a[j] ^= a[j ^ (1 << i)]
        assert a[subset] == 1 and not any(a[subset + 1:])


def collatz(m):
    r = m//2
    ell = m + 1
    inv = {parity(x, ell): x for x in range(1 << ell)}
    assert len(inv) == 1 << ell
    total = 0
    for k in range(1, m.bit_length()):
        s, d = 1 << k, k + 2
        assert d + r <= ell
        u, remainder = divmod(3**s - 1, 1 << d)
        assert remainder == 0 and u & 1
        perm = []
        for y in range(1 << r):
            x = (1 << (2*m)) + (y << m) + (1 << m) - (1 << (m-s))
            assert x.bit_length() == 2*m + 1
            a = run(tick, x, m)
            assert a == 3**s * ((1 << m) + y + 1) - 1
            p = parity(x, m + ell)
            assert p & mask(m) == mask(s) << (m-s)
            assert inv[p >> m] == a & mask(ell)
            z = (inv[p >> m] - (3**s * ((1 << m) + 1) - 1) - y) & mask(ell)
            assert z & mask(d) == 0
            value = (z >> d) & mask(r)
            assert value == (u*y) & mask(r)
            perm.append(value)
            total += 1
        if r <= 7:
            check_monomials(perm)
    return total


def control(m):
    total = 0
    for s in range(1, m + 1):
        perm = []
        for y in range(1 << m):
            p = (1 << (2*m)) + (y << m) + (1 << (m-s))
            result = run(gray, p, m)
            assert run(alternative, spread(p), 2*m) == spread(result)
            product = (1 << m) + y
            for _ in range(s):
                product ^= product << 1
            assert result == (1 ^ product)
            perm.append(reverse((result >> s) & mask(m), m))
            total += 1
        # Read inputs and outputs from high to low in this control.
        check_monomials([perm[reverse(i, m)] for i in range(1 << m)])
    return total


def exact_shift(m):
    """Two copies, m a power of two. Remove the marker by XOR."""
    def product(y, s):
        x = (1 << (2*m)) + (1 << (m-s))
        return run(gray, x + (y << m), m) ^ run(gray, x, m)

    r = m//2
    for s in range(1, r + 1):
        for y in range(1 << r):
            mid = reverse(product(y, s), m)
            out = product(mid, m-s) & mask(m)
            assert out == reverse(y, r) << (r-s)
    return r * (1 << r)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    print("T and parity instances:", sum(map(collatz, range(8, 17))))
    print("Gray and U instances:", sum(map(control, range(1, 8))))
    print("Exact two-copy shifts:", sum(map(exact_shift, [2, 4, 8, 16])))
    print("Finite checks passed. No test of the asymptotic assumptions.")
