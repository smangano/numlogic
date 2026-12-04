"""Exact searches for gap-four Mersenne merges in deep dyadic shells."""

from collections import defaultdict
from sys import argv


def trace(value, length):
    """Return the endpoint and number of odd steps."""
    odds = 0
    for _ in range(length):
        odds += value & 1
        value = (3 * value + 1) // 2 if value & 1 else value // 2
    return value, odds


def residue(n):
    """Find the certified exponent class in the shell with valuation n."""
    odd = n % 2
    width, target = (9, 237) if odd else (11, 1833)
    steps = n + 2 + width
    factor = 3 ** ((n - 2) // 2)
    coefficient = 1

    def test(coefficient, bits):
        modulus = 1 << (n + 2 + bits)
        power = pow(3, (1 << n) * coefficient, modulus)
        assert (power - 1) % (1 << (n + 2)) == 0
        quotient = (power - 1) >> (n + 2)
        return (factor * quotient - target) % (1 << bits) == 0

    assert test(coefficient, 1)
    for bits in range(2, width + 1):
        choices = [b for b in (coefficient, coefficient + (1 << (bits - 1))) if test(b, bits)]
        assert len(choices) == 1
        coefficient = choices[0]

    r = 1 + (coefficient << n)
    period = 1 << (n + width)
    modulus = 1 << steps
    base = pow(3, r - 4, modulus)
    assert pow(3, period, modulus) == 1
    lower, lower_odds = trace(base - 1, steps)
    upper, upper_odds = trace(81 * base - 1, steps)
    assert lower == upper and lower_odds == upper_odds + 4
    return r, period, steps


def absorption_after_reset(offset, free_steps=253, limit=24000):
    """Count merger certificates, discarding rather than crediting pruned paths."""
    states = {(3, offset): 1}
    powers = [3**k for k in range(free_steps + 4)]
    absorbed = discarded = 0

    def add(d, a, weight):
        nonlocal absorbed
        if (d, a) == (0, 0):
            absorbed += weight
        else:
            following[d, a] += weight

    for t in range(1, free_steps + 1):
        following = defaultdict(int)
        absorbed *= 2
        discarded *= 2
        for (d, a), weight in states.items():
            if a % 2 == 0:
                add(d, a // 2, weight)
                add(d, (3*a + 1 - powers[d]) // 2, weight)
            else:
                add(d+1, (3*a + 1) // 2, weight)
                if d:
                    add(d-1, (a - powers[d-1]) // 2, weight)
                else:
                    add(1, (1 - 3*a) // 2, weight)
        if len(following) > limit:
            ranked = sorted(following.items(), key=lambda item: item[1], reverse=True)
            discarded += sum(weight for _, weight in ranked[limit:])
            following = dict(ranked[:limit])
        states = following
        assert sum(states.values()) + discarded + absorbed == 1 << t
    return absorbed, 1 << free_steps


def verify_odd_mersennes(limit):
    """Replay odd Mersenne starts in a finite range in blocks of 12 steps."""
    width = 12
    mask = (1 << width) - 1
    table = [(end, 3**s) for end, s in
             (trace(a, width) for a in range(mask + 1))]
    crest = 3
    for r in range(3, limit + 1, 2):
        crest *= 9
        value = crest - 1
        t = r
        while value > 2 and t < 12*r + 1000:
            offset, slope = table[value & mask]
            value = (value >> width)*slope + offset
            t += width
        if value not in (1, 2):
            raise ValueError(f"No terminal-cycle certificate for exponent {r}")
    print("verified odd exponents through", limit)


def check_doubly_restricted_example():
    r, h = 53747713, 24621
    base = pow(3, r - 2, 1 << h)
    lower, lower_odds = trace(base - 1, h)
    upper, upper_odds = trace(9 * base - 1, h)
    assert lower == upper and (upper_odds, lower_odds) == (12288, 12290)
    print("doubly restricted example", r, "post-crest steps", h, "gap", 2)


if __name__ == "__main__":
    for n in range(3, 65):
        r, period, steps = residue(n)
        if n < 9 or n in (13, 64):
            print("shell", n, "exponent", r, "mod", period, "suffix", steps)
    for parity, offset in (("odd", -13), ("even", -91)):
        count, denominator = absorption_after_reset(offset)
        print(parity, "lower bound", count, "/", denominator, count / denominator)

    check_doubly_restricted_example()
    if len(argv) == 2:
        verify_odd_mersennes(int(argv[1]))
