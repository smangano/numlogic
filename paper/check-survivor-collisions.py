"""Find all first collisions through tick 34, at every eligible input width.

Run with Python 3.8 or later. Both seeds must be greater than 1, have
the same width n >= i, and stay at or above their respective starts
through tick i. No condition is imposed after tick i. This is an
integer-only enumeration, separate from the Lean checks.

Two facts from mathlib/SmallMachineRankSurvivorFibers.lean suffice.

* At a surviving prefix of length j with a odd ticks, prefix_affine
  gives 2^j x <= 2^j T^j(x) <= 3^a (x+j). If 3^a < 2^j then
  x <= j 3^a / (2^j - 3^a). For j <= 34 this forces x <= 686.
  Check all widths through ten bits directly. At larger widths
  survival is equivalent to 3^a >= 2^j at every prefix, since the
  additive term in T^j is nonnegative.
* For two survivors x < y colliding at tick i, survivor_collision_gap
  gives a common odd count k and 0 < d = y-x <= i. The first tick
  is injective on odd inputs. Surviving two ticks at large widths
  forces the first two ticks odd, so x and y are both 3 mod 4.

For the smaller seed let p_1 < ... < p_k be the zero-based positions
of its odd ticks. Then 2^i T^i(x) = 3^k x + E, where

    E = sum(3^(k-j) 2^p_j for j = 1,...,k).

The prefix just before the j-th odd tick has j-1 odds. Consequently
p_j <= floor(log2(3^(j-1))) and p_j <= i-k+j-1 by the space remaining.
The larger seed's correction E' is at least 3^k - 2^k, attained by
putting its k odd ticks first. A collision needs E = E' + d 3^k.
Enumerate only words whose E can reach this threshold, bounding the
unfilled suffix with the two position bounds above.

Each E determines x modulo 2^i because 3^k is odd. Adding 2^i to a
seed preserves its first i parities (after j ticks the change is
3^a 2^(i-j)). Thus testing the two residues determines both words,
including all their prefix inequalities, and the final correction
identity decides equality of the endpoints for every lift by 2^i.
The same-width condition is applied to the lifted pair.
"""


def step(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def check_small_widths():
    bound = max(j * 3**a // (2**j - 3**a)
                for j in range(1, 35) for a in range(j) if 3**a < 2**j)
    assert bound == 686 < 2**10
    for n in range(2, 11):
        current = [(x, x) for x in range(2**(n-1), 2**n)]
        for _ in range(n):
            advanced = [(x, step(y)) for x, y in current]
            current = [(x, y) for x, y in advanced if y >= x]
            assert len({y for _, y in current}) == len(current)
    print("Widths 2 through 10 checked directly. No collisions.")


def word(x, ticks):
    """Compute odd count, correction and multiplicative prefix test."""
    odds = correction = 0
    safe = True
    for j in range(ticks):
        if x % 2:
            odds += 1
            correction = 3 * correction + 2**j
        x = step(x)
        safe &= 3**odds >= 2**(j+1)
    return odds, correction, safe


def corrections(ticks, k, d):
    """Generate E with enough remaining room to meet the collision test."""
    target = (d + 1) * 3**k - 2**k
    # Index u runs from 0 to k-1 and represents p_(u+1).
    last = [min((3**u).bit_length() - 1, ticks-k+u) for u in range(k)]
    suffix = [0] * (k+1)
    for u in reversed(range(k)):
        suffix[u] = suffix[u+1] + 3**(k-1-u) * 2**last[u]

    def visit(u, first, total):
        if total + suffix[u] < target:
            return
        if u == k:
            yield total
            return
        for p in range(first, last[u]+1):
            yield from visit(u+1, p+1, total + 3**(k-1-u) * 2**p)

    yield from visit(0, 0, 0)


def search(ticks):
    candidates = 0
    collisions = []
    modulus = 2**ticks
    for k in range(1, ticks+1):
        if 3**k < modulus:
            continue
        inverse = pow(3**k, -1, modulus)
        for d in range(4, ticks+1, 4):
            for e in corrections(ticks, k, d):
                candidates += 1
                x = (-e * inverse) % modulus
                assert word(x, ticks) == (k, e, True)
                if word(x+d, ticks) == (k, e - d * 3**k, True):
                    collisions.append((x, d, k))
    return candidates, sorted(collisions)


def check_witness():
    x, y = 15231450875, 15231450879
    assert x.bit_length() == y.bit_length() == 34
    assert word(x, 34) == (22, 162145464701, True)
    assert word(y, 34) == (22, 36621226265, True)
    a, b = x, y
    for _ in range(34):
        assert a != b
        a, b = step(a), step(b)
        assert a >= x and b >= y
    assert a == b == 27822043514
    print(f"Seeds {x} and {y} first meet at tick 34 at {a}.")


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable the verification checks.")
    check_small_widths()
    for ticks in range(2, 35):
        candidates, collisions = search(ticks)
        assert candidates == {32: 12, 33: 79, 34: 525}.get(ticks, 0)
        if ticks < 34:
            assert not collisions
        if candidates:
            print(f"Tick {ticks}, {candidates} candidates, {len(collisions)} collisions.")
    residues = [5348744187, 7435082747, 11843133435, 15231450875, 15257926651]
    assert collisions == [(x, 4, 22) for x in residues]
    assert all(x+4 < 2**34 for x in residues)
    # At greater widths add 2^(n-1) to each residue and to its partner.
    print("Lower residues mod 2^34, all with gap 4 and 22 odd ticks:", residues)
    print("Lower seeds at width 34:", [x for x in residues if x.bit_length() == 34])
    check_witness()


if __name__ == "__main__":
    main()
