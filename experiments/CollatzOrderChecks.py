"""Exact rational recurrence checks. Run with python3 -B CollatzOrderChecks.py."""

from math import gcd

from CollatzGrowthChecks import check_trajectory
from CollatzMinimumSeed import step


def orders(seq):
    """Berlekamp-Massey over Q using primitive integer connection polynomials.

    C[0] multiplies the newest term. The order is tracked separately
    because the last coefficients can be zero after an initial transient.
    """
    C, B, old_discrepancy = [1], [1], 1
    r, shift = 0, 1
    profile = [0]
    for i, _ in enumerate(seq):
        discrepancy = sum(c * seq[i-j] for j, c in enumerate(C))
        if discrepancy:
            previous = C
            C = [old_discrepancy * c for c in C]
            C.extend([0] * (shift + len(B) - len(C)))
            for j, c in enumerate(B):
                C[shift+j] -= discrepancy * c
            divisor = gcd(*C) * (1 if C[0] > 0 else -1)
            C = [c // divisor for c in C]
            if 2*r <= i:
                r = i + 1 - r
                B, old_discrepancy, shift = previous, discrepancy, 0
        shift += 1
        assert C[0] > 0 and len(C) <= r + 1
        assert r == profile[-1] or r + profile[-1] == i+1
        profile.append(r)
    assert all(sum(c * seq[i-j] for j, c in enumerate(C)) == 0
               for i in range(r, len(seq)))
    return profile


def entry_test(x, g):
    y = x
    for t in range(1000):
        if y in (1, 2):
            break
        y = step(y, g)
    else:
        raise AssertionError("Example exceeded the finite check horizon")
    n = 2*t + 3
    b = check_trajectory(x, n+24, g)[2]
    L = orders(b)
    assert all(r == t+2 for r in L[n:])
    for i, r in enumerate(L):
        if not g:
            d = i-r
            assert i <= max((d+1)**2, 16*d + 3 + x.bit_length())
            if i >= max((r+1)**2, 16*r + 3 + x.bit_length()):
                assert r == t+2
    print(f"{'G' if g else 'T'}  x={x:4d}  entry={t:3d}  n>={n:3d}  order={t+2:3d}")


def delayed_failure(p, q):
    """Two periodic pulse trains agree with legal bits until their first overlap."""
    assert 1 < p < q and gcd(p, q) == 1
    m = p*q-1
    limit = 3*m+1  # First failure, indexed from zero.
    z = []
    for j in range(m+1):
        e = int((j+1) % p == 0) + int((j+1) % q == 0)
        unit = 24**j
        z.extend((unit, 2*unit, 4*unit*(1+2*e)))
    b = [(6*u-v)//4 for u, v in zip(z, z[1:])]
    assert all(6*u-v == 4*bi for u, v, bi in zip(z, z[1:], b))
    assert all(b[i] in (0, z[i]) for i in range(limit))
    assert b[limit] not in (0, z[limit])
    for a in (z, b):
        for i in range(len(a) - 3*(p+q)):
            assert (a[i+3*(p+q)] - 24**q*a[i+3*p] - 24**p*a[i+3*q]
                    + 24**(p+q)*a[i]) == 0

    # The legal pairs are realized by the shifted variable w=(x+5)/2.
    # The smallest w>=3 in the residue class also realizes the next odd bit.
    modulus = 8**m
    A, B = 9**p - 8**p, 9**q - 8**q
    w = (-8**(p-1)*pow(A, -1, modulus) - 8**(q-1)*pow(B, -1, modulus) - 3) % modulus + 3
    assert (w*A*B + 8**(p-1)*B + 8**(q-1)*A) % modulus == 0
    assert (w+2)*9**(p+q) >= modulus
    x = 2*w - 5
    actual = check_trajectory(x, limit+1, False)[2]
    assert actual[:limit] == b[:limit] and actual[limit] != b[limit]
    L = orders(actual)
    assert L[limit] <= 3*(p+q)
    assert L[limit+1] + L[limit] == limit+1
    print(f"p={p:2d} q={q:2d}  first failure={limit:4d}  "
          f"order={L[limit]:3d} -> {L[limit+1]:4d}  seed bits={x.bit_length():4d}")


if __name__ == "__main__":
    for seed in (1, 2, 3, 7, 27, 97, 703):
        for neighbor in (False, True):
            entry_test(seed, neighbor)
    for k in (5, 8, 12, 16, 24):
        delayed_failure(k, k+1)
