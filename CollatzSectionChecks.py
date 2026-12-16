"""Exact checks of the two-prefix comparison from the 16 December board reply.

Run python3 -B CollatzSectionChecks.py. The two constants are 1.
Use the canonical finite parity permutations to test both orientations.
"""
from itertools import product

from CollatzRecodingChecks import inverse, parity_table, step


def sections(table, cut):
    """All remaining tables, one per different function, ignoring low outputs."""
    stride = 1 << cut
    return {tuple(y >> cut for y in table[p::stride]) for p in range(stride)}


def odd_lift(a, n, k):
    """Find the prefix for n odd ticks, then iterate each input directly."""
    prefix = parity_table(n, a).index((1 << n) - 1)
    modulus = 1 << (2*k)
    lift = []
    for z in range(modulus):
        x = prefix + (z << n)
        for _ in range(n):
            assert x & 1
            x = step(x, a)
        lift.append(x % modulus)
    assert all(y == (lift[0] + a**n * z) % modulus for z, y in enumerate(lift))
    return prefix, lift


def check(a, b, n):
    k = max(1, (max(a, b)**n - 1).bit_length())
    width = n + 2*k
    p, A = odd_lift(a, n, k)
    _, B = odd_lift(b, n, k)
    ca, cb = len(sections(A, k)), len(sections(B, k))
    assert a**n <= ca <= a**n + 1 and b**n <= cb <= b**n + 1
    qa, ib = parity_table(width, a), inverse(parity_table(width, b))
    for flip in (False, True):
        mask = (1 << width) - 1 if flip else 0
        H = [ib[word ^ mask] for word in qa]
        U = [y >> n for y in H[0::1 << n]]
        V = [y >> n for y in H[p::1 << n]]
        # Eliminate H at precision 2k, then check on the entire suffix space.
        if flip:
            assert all(B[U[y]] == V[z] for z, y in enumerate(A))
        else:
            assert all(U[y] == B[V[z]] for z, y in enumerate(A))
        su, sv = sections(U, k), sections(V, k)
        q = len(su | sv)  # Only the two chosen groups of prefixes.
        assert max(ca, cb) <= len(su)*len(sv)*min(ca, cb)
        assert max(a, b)**n <= q*q*(min(a, b)**n + 1)
    return width


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O for the assertions.")
    widths = [check(a, b, n) for n, limit in [(1, 9), (2, 9), (3, 5)]
              for a, b in product(range(1, limit+1, 2), repeat=2)]
    print(f"Verified {2*len(widths)} cases, maximum width {max(widths)}.")
