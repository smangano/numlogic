"""Exact mixed binary/ternary rank witnesses for alternating aligned pairs."""

import argparse


def valuation2(n):
    """The exponent of 2 in a positive integer."""
    return (n & -n).bit_length() - 1


def double_steps(w):
    """Count complete 0,1 pairs by iterating the two arithmetic rules."""
    steps = 0
    while w % 8 == 0:
        after_zero = 9 * (w // 8)
        if after_zero % 8 != 7:
            break
        w = (9 * after_zero + 1) // 8
        steps += 1
    return steps


def ternary_digits(j, width):
    digits = []
    for _ in range(width):
        j, digit = divmod(j, 3)
        digits.append(str(digit))
    return "".join(reversed(digits))


def mixed_witness(dimension):
    """Return prefixes, fixed-length trit suffixes and the exact duration matrix."""
    size = dimension + 2  # An affine interpretation has linear rank at most d+1.
    width, scale = 0, 1
    while scale < size:
        width += 1
        scale *= 3
    suffixes = [ternary_digits(j, width) for j in range(size)]
    off_diagonal_bound = (size - 1).bit_length() - 1
    target = (size - 1) * (off_diagonal_bound // 6) + 1
    power = 1 << (6 * target)
    modulus = 2 * power
    inverse = pow(17 * scale, -1, modulus)

    prefixes, matrix = [], []
    for i in range(size):
        # Force v₂(17*(scale*u+i)+8) to be exactly 6*target.
        u = ((power - 17 * i - 8) * inverse) % modulus
        if u < 8:
            u += modulus
        prefixes.append(u)
        row = []
        for j, suffix in enumerate(suffixes):
            w = u
            for digit in suffix:
                w = 3 * w + int(digit)
            assert w == scale * u + j
            length = double_steps(w)
            expected = target if j == i else valuation2(abs(j - i)) // 6
            assert length == expected == valuation2(17 * w + 8) // 6
            if size <= 8 and i != j:
                assert w % 8 != 0  # Not even the initial 0 step can occur.
            row.append(length)
        assert row[i] > sum(row) - row[i]  # Strict dominance gives full rank.
        matrix.append(row)
    return prefixes, suffixes, matrix


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dimension", type=int, default=6)
    args = parser.parse_args()
    if args.dimension < 1:
        parser.error("dimension must be positive")
    prefixes, suffixes, matrix = mixed_witness(args.dimension)
    print("Ternary suffixes:", " ".join(suffixes))
    print("Binary prefix | complete 0,1 pairs after each suffix")
    for prefix, row in zip(prefixes, matrix):
        print(f"{prefix:b} |", *row)
    print(f"Exact rank {len(matrix)} by strict row diagonal dominance.")
