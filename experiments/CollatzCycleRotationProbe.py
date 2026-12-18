"""Exact cycle-word census for 17 A=110 and 7 B=10, in trajectory order.

Run with python3 -B CollatzCycleRotationProbe.py. Hamming distances compare
24 block labels to a nonidentity cyclic rotation of those same labels.

Both block maps A(x)=(9x+5)/8 and B(x)=(3x+1)/4 end at 1 mod 3.
Consequently A always ends at 22 mod 27, and the first odd step of the
following block reaches 20 mod 27. This applies to any cyclic A/B word
containing A and explains the reported visitation counts.

For two distinct block boundaries, following common future bits up to the
first unequal parity removes exactly the power of 2 in their difference.
Just after unequal past bits the residues are 2 and 1 mod 3, respectively:
a 1 gives 2, and a 0 always follows a 1. Each odd step in their subsequent
common suffix contributes one factor of 3. Thus the two matched windows
account for all factors of 2 and 3.
"""

from collections import Counter
from itertools import combinations
from math import comb, gcd


A_COUNT, B_COUNT = 17, 7
WIDTH = A_COUNT + B_COUNT
MODULUS, TARGET = 27, 20
MOTIFS = ("110", "10")


def rotations(mask):
    full_mask = (1 << WIDTH) - 1
    for _ in range(WIDTH - 1):
        mask = ((mask << 1) & full_mask) | (mask >> (WIDTH - 1))
        yield mask


def representatives():
    for positions in combinations(range(WIDTH), B_COUNT):
        mask = sum(1 << i for i in positions)
        if all(mask < other for other in rotations(mask)):
            yield mask


def offset(bits):
    """Return C in the fixed-point equation (2^K - 3^S)x = C."""
    value = 0
    for i, bit in enumerate(bits):
        if bit == "1":
            value = 3 * value + (1 << i)
    return value


def matched_divisor(bits, first, second):
    """2^l 3^r from l common future bits and r ones in the common past."""
    length = len(bits)
    future = 0
    while future < length:
        if bits[(first + future) % length] != bits[(second + future) % length]:
            break
        future += 1
    assert future < length
    past_ones = 0
    for k in range(1, length + 1):
        bit = bits[(first - k) % length]
        if bit != bits[(second - k) % length]:
            break
        past_ones += bit == "1"
    return (1 << future) * 3**past_ones


def difference_minima(boundaries, word):
    """Compare direct factor stripping to the powers forced by matched bits."""
    motifs = [MOTIFS[0] if label == "A" else MOTIFS[1] for label in word]
    bits = "".join(motifs)
    starts = []
    position = 0
    for motif in motifs:
        starts.append(position)
        position += len(motif)
    stripped_witnesses = []
    matched_witnesses = []
    exact = 0
    for i, j in combinations(range(len(boundaries)), 2):
        difference = abs(boundaries[i] - boundaries[j])
        if difference == 0:
            continue
        divisor = matched_divisor(bits, starts[i], starts[j])
        matched, remainder = divmod(difference, divisor)
        assert remainder == 0
        matched_witnesses.append((matched, i, j))
        for prime in (2, 3):
            while difference % prime == 0:
                difference //= prime
        stripped_witnesses.append((difference, i, j))
        exact += matched == difference
    return min(stripped_witnesses), min(matched_witnesses), exact


def probe(mask, denominator, inv_denominator):
    motifs = [MOTIFS[(mask >> i) & 1] for i in range(WIDTH)]
    bits = "".join(motifs)
    start = offset(bits)
    # For the rational point y/D the shortcut odd update sends y to
    # (3y+D)/2. Its residue modulo 27 is y times inverse(D).
    numerator = start
    residue = start * inv_denominator % MODULUS
    inv_two = pow(2, -1, MODULUS)
    hit = boundary_hit = False
    boundaries = []
    for i, motif in enumerate(motifs):
        boundaries.append(numerator)
        assert residue % 3 == 1
        boundary_hit |= residue == TARGET
        for bit in motif:
            assert numerator % 2 == int(bit)
            assert residue == numerator * inv_denominator % MODULUS
            hit |= residue == TARGET
            if bit == "1":
                numerator = 3 * numerator + denominator
                residue = 3 * residue + 1
            numerator //= 2
            residue = residue * inv_two % MODULUS
        if motif == "110":
            assert residue == 22
        if i == 0:
            first_len = len(motif)
            assert numerator == offset(bits[first_len:] + bits[:first_len])
    assert numerator == start
    distance = min((mask ^ other).bit_count() for other in rotations(mask))
    return distance, hit, boundary_hit, boundaries


def main():
    steps = 3 * A_COUNT + 2 * B_COUNT
    ones = 2 * A_COUNT + B_COUNT
    denominator = (1 << steps) - 3**ones
    assert gcd(denominator, 6) == 1
    assert denominator > 0 and gcd(denominator, MODULUS) == 1
    inv_denominator = pow(denominator, -1, MODULUS)
    counts = Counter()
    distance_ten_minima = []
    matched_minima = []
    exact_matches = 0
    raw_minima = []
    interior_only = integral = 0
    for mask in representatives():
        distance, hit, boundary_hit, boundaries = probe(mask, denominator, inv_denominator)
        counts[distance, hit] += 1
        interior_only += hit and not boundary_hit
        integral += boundaries[0] % denominator == 0
        if distance == 10:
            # All boundaries are distinct in this primitive family.
            assert len(set(boundaries)) == WIDTH
            ordered = sorted(boundaries)
            raw_minima.append(min(b - a for a, b in zip(ordered, ordered[1:])))
            word = "".join("B" if (mask >> k) & 1 else "A" for k in range(WIDTH))
            (smallest, i, j), (matched, _, _), exact = difference_minima(boundaries, word)
            distance_ten_minima.append((smallest, word, i, j))
            matched_minima.append(matched)
            exact_matches += exact

    total = sum(counts.values())
    # Any repetition count would divide both multiplicities.
    assert gcd(A_COUNT, B_COUNT) == 1 and total * WIDTH == comb(WIDTH, B_COUNT)
    print(f"K={steps} S={ones} D={denominator} necklaces={total}")
    print("min_block_hamming  misses_20_mod_27  hits_20_mod_27")
    distances = sorted({distance for distance, _ in counts})
    for distance in distances:
        print(f"{distance:17d}  {counts[distance, False]:16d}  {counts[distance, True]:14d}")
    for limit in (2, 4):
        near = sum(count for (d, _), count in counts.items() if d <= limit)
        near_hit = sum(counts[d, True] for d in distances if d <= limit)
        print(f"distance <= {limit}: {near}; also hits 20: {near_hit}")
    hits = sum(counts[d, True] for d in distances)
    print(f"hits anywhere: {hits}; hits only inside motifs: {interior_only}")
    print(f"positive integer cycle necklaces: {integral}")
    print(f"distance 10 with raw difference below D: {sum(v < denominator for v in raw_minima)}")
    print(f"distance 10 with raw difference below 6D: {sum(v < 6 * denominator for v in raw_minima)}")
    print(f"smallest raw difference at distance 10: {min(raw_minima)}")
    below = sum(value < denominator for value, _, _, _ in distance_ten_minima)
    largest, word, i, j = max(distance_ten_minima)
    print(f"distance 10 with stripped difference below D: {below}/{len(distance_ten_minima)}")
    print(f"largest minimum: {largest}; word: {word}; zero-based boundaries: {i}, {j}")
    matched_below = sum(v < denominator for v in matched_minima)
    comparisons = comb(WIDTH, 2) * len(matched_minima)
    print(f"distance 10 with matched-window quotient below D: {matched_below}/{len(matched_minima)}")
    print(f"largest minimum matched-window quotient: {max(matched_minima)}")
    print(f"matched divisor strips all powers of 2 and 3: {exact_matches}/{comparisons} pairs")


if __name__ == "__main__":
    main()
