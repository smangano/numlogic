"""Exact two-sided spacing witnesses at selected near-critical cycle counts.

Read bits in time order. Compare positions up to 32 shortcut steps on either
side of the chosen cut, allowing a common window of up to 32 bits on
each side. A strict violation on any pair excludes integrality. A failed
search in this limited pool would be inconclusive.
"""

from itertools import combinations
from math import gcd
from random import Random


BITS = {"A": "110", "B": "10"}
WINDOW = 32


def affine(bits):
    """Return (power of three, offset) for a shortcut word, dividing by 2^length."""
    if len(bits) <= 128:
        multiplier = 1
        offset = 0
        for i, bit in enumerate(bits):
            if bit == "1":
                multiplier *= 3
                offset = 3 * offset + (1 << i)
        return multiplier, offset
    middle = len(bits) // 2
    left_mul, left_off = affine(bits[:middle])
    right_mul, right_off = affine(bits[middle:])
    return right_mul * left_mul, right_mul * left_off + (right_off << middle)


def junction_numerators(bits, start, denominator):
    """Read forward and backward from the cut, over the common denominator."""
    n = len(bits)
    entries = {0: start}
    value = start
    for i in range(min(n, WINDOW)):
        assert value % 2 == int(bits[i])
        value = (3 * value + denominator if bits[i] == "1" else value) // 2
        entries[(i + 1) % n] = value
    value = start
    for i in range(n - 1, max(-1, n - WINDOW - 1), -1):
        value *= 2
        if bits[i] == "1":
            value, rem = divmod(value - denominator, 3)
            assert rem == 0
        assert value % 2 == int(bits[i]) and entries.get(i, value) == value
        entries[i] = value
    return entries


def compare(bits):
    """Return the greatest integer e for which the best tested ratio is < 2^-e."""
    assert "00" not in bits + bits
    mul, start = affine(bits)
    denominator = (1 << len(bits)) - mul
    assert denominator > 0 and gcd(denominator, 6) == 1
    entries = junction_numerators(bits, start, denominator)
    # A capped forward prefix is in low-to-high order. Reversing time puts
    # the nearest past decision in the low bit of its past mask.
    masks = {}
    n = len(bits)
    depth = min(n, WINDOW)
    mask = (1 << depth) - 1
    for i in entries:
        future = sum((bits[(i + j) % n] == "1") << j for j in range(depth))
        past = sum((bits[(i - j - 1) % n] == "1") << j for j in range(depth))
        masks[i] = future, past
    best = None
    for i, j in combinations(entries, 2):
        difference = abs(entries[i] - entries[j])
        if difference == 0:
            continue
        future_xor = masks[i][0] ^ masks[j][0]
        past_xor = masks[i][1] ^ masks[j][1]
        two_power = (future_xor & -future_xor) if future_xor else (1 << depth)
        past_match = ((past_xor & -past_xor) - 1) if past_xor else mask
        past_ones = (masks[i][1] & past_match).bit_count()
        divisor = two_power * 3**past_ones
        if best is None or difference * best[1] < best[0] * divisor:
            best = difference, divisor, i, j
    difference, divisor, i, j = best
    assert difference % divisor == 0
    numerator = difference // divisor
    # Largest integer e with numerator * 2^e < denominator.
    exponent = denominator.bit_length() - numerator.bit_length()
    if numerator << max(0, exponent) >= denominator << max(0, -exponent):
        exponent -= 1
    return exponent, i, j


def arm_order(a, b, seed):
    """Keep a prescribed drift on each arm while permuting within short groups."""
    n = a + b
    first = n * 55 // 100
    first_b = first * 17 // 100
    result = []
    rng = Random(seed)
    for length, count_b in ((first, first_b), (n - first, b - first_b)):
        for i in range(0, length, 12):
            end = min(i + 12, length)
            b_part = end * count_b // length - i * count_b // length
            group = list("B" * b_part + "A" * (end - i - b_part))
            rng.shuffle(group)
            result.extend(group)
    return "".join(result)


def report(label, motifs):
    bits = "".join(BITS[c] for c in motifs)
    exponent, i, j = compare(bits)
    print(f"{label:18s} K={len(bits):6d} S={bits.count('1'):6d} "
          f"ratio < 2^({-exponent:d}) at ({i},{j})")
    return exponent


def main():
    # On the actual integer cycle 1,2 the only ratio is exactly one.
    assert compare("10")[0] == -1
    # The nonintegral words AB and BA are rotations of the same cycle.
    assert report("AB control", "AB") >= 0
    for a, b in ((17, 7), (127, 52), (403, 165), (6475, 2651)):
        n = a + b
        balanced = "".join("B" if (j + 1) * b // n > j * b // n else "A"
                           for j in range(n))
        for label, word in (("balanced", balanced), ("two runs", "A" * a + "B" * b),
                            ("permuted arms", arm_order(a, b, 73))):
            assert report(label, word) >= 0
    for m, n in ((5, 2), (37, 14), (18262, 6899)):
        rng = Random(73)
        macros = [rng.choice(("AB", "BA")) + tail
                  for amount, tail in ((m, "AAAA"), (n, "AABBB"))
                  for _ in range(amount)]
        assert report("17-step arms", "".join(macros)) >= 0


if __name__ == "__main__":
    main()
