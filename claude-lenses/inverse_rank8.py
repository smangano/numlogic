"""Verify one optimal rank-8 exception set and count its fast representatives.

Run with Python 3. The first parity is the leftmost character in a printed
word and the least significant bit in its integer encoding, as in localrank.py.
All orbit times count ordinary Collatz steps, including the division after
each odd input. At X=2^w the default deadline is 7w, inclusive.
Optional --deep-widths tests refinements obtained by appending even shortcuts.
"""

import argparse
from collections import Counter


WIDTH = 9
MODULUS = 1 << WIDTH
VERTICES = MODULUS // 2
EXCEPTIONS = {
    124, 188, 246, 252, 366, 374, 378, 380, 414, 430,
    438, 444, 476, 477, 495, 500, 501, 502, 508, 511,
}

# Periodic temporal words describing a fractional packing of expanding cycles.
# Numbers give weights in sixths. This certificate and EXCEPTIONS were found
# using linear and integer programming over simple cycles (lengths <= 15 were
# enough for the lower bound). Only exact integer checks are needed to replay.
PACKING = {
    6: "1 011",
    4: """001111 010111 0111111 00011011111 00011111011 00100111111
          00101101111 00110011111 00110111011 00111101101 01010101111
          001110110111 0101101011111""",
    3: "00001111111 00001011111111 00001111111101",
    2: """0111 01111 0011111 00011101111 00011110111 00101110111
          00101111011 00101111101 00110101111 00110111101 00111010111
          00111011101 01010110111 01010111011 01101111111 001010111111
          001111110101 00010111011111 00011111011101 00111101011011
          000111011110111""",
    1: "0010111111101",
}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def lower_certificate():
    edge_load = Counter()
    total = 0
    for weight, periods in PACKING.items():
        for period in periods.split():
            length = len(period)
            check(3 ** period.count("1") > 2 ** length, "cycle must expand")
            for start in range(length):
                edge = sum(
                    int(period[(start + j) % length]) << j for j in range(WIDTH)
                )
                edge_load[edge] += weight
            total += weight
    check(max(edge_load.values()) <= 6, "packing exceeds an edge capacity")
    check(total == 116, "packing total differs from 116 sixths")
    return (total + 5) // 6


def upper_certificate():
    # log2(3) < 317/200. The extra integer unit gives strict slack on every
    # edge, even when the input is even. A height h with h[t] >= h[s]+weight
    # gives V(n) = log2(n) - h[s]/51400 on the first eight parity bits s.
    check(3 ** 200 < 2 ** 317, "invalid rational majorant for log2(3)")
    edges = [
        (e % VERTICES, e >> 1, 257 * (317 * (e & 1) - 200) + 1)
        for e in range(MODULUS) if e not in EXCEPTIONS
    ]
    heights = [0] * VERTICES
    for _ in range(VERTICES - 1):
        changed = False
        for source, target, weight in edges:
            candidate = heights[source] + weight
            if candidate > heights[target]:
                heights[target] = candidate
                changed = True
        if not changed:
            break
    check(all(heights[t] >= heights[s] + w for s, t, w in edges),
          "complement has no valid height certificate")
    # (3+1/n)^200 decreases with n, so the bound includes the actual +1 at
    # every odd n >= 12825.
    n = 12825
    check((3 * n + 1) ** 200 <= (2 ** 317) * n ** 200, "odd-step bound failed")
    return len(EXCEPTIONS)


def shortcut_prefix(n):
    word = 0
    for j in range(WIDTH):
        if n & 1:
            word |= 1 << j
            n = (3 * n + 1) // 2
        else:
            n //= 2
    return word, n


def inverse_ball(depth):
    """First-hit distances to 1 through depth, with no bound on node values."""
    distances = {1: 0}
    level = [1]
    for steps in range(1, depth + 1):
        children = []
        for n in level:
            children.append(2 * n)
            if n % 6 == 4 and n != 4:
                children.append((n - 1) // 3)
        for n in children:
            check(n not in distances, "duplicate node in inverse tree")
            distances[n] = steps
        level = children
    return distances


def meets_tree(n, deadline, depth, distances):
    # Every path reaching 1 by D enters the depth-d ball by max(D-d,0).
    # In particular a path may leave [1,X] before meeting the tree.
    for elapsed in range(max(0, deadline - depth) + 1):
        tail = distances.get(n)
        if tail is not None:
            return elapsed + tail <= deadline
        n = 3 * n + 1 if n & 1 else n // 2
    return False


def direct_hit(n, deadline):
    # Independent replay by shortcuts with the exact ordinary-step costs.
    steps = 0
    while n != 1 and steps < deadline:
        if n & 1:
            n = (3 * n + 1) // 2
            steps += 2
        else:
            n //= 2
            steps += 1
    return n == 1 and steps <= deadline


def census(starts, deadline_at, depth, tree):
    counts = [0] * MODULUS
    for n in starts:
        deadline = deadline_at(n)
        hit = meets_tree(n, deadline, depth, tree)
        if hit != direct_hit(n, deadline):
            raise ValueError(f"inverse/forward disagreement for {n}")
        if hit:
            counts[n % MODULUS] += 1
    return counts


def deep_refinements(width, residues, depth, tree):
    m = (width - 1).bit_length()
    k = width - m
    size = 1 << m
    modulus = 1 << (k - WIDTH)
    budget = width + 7 * m
    counts = {}
    for r in residues:
        word, b9 = shortcut_prefix(r)
        odd = word.bit_count()
        slope = 3 ** odd
        # T^9(r + 512u) = b9 + slope*u. The next k-9 inputs must be even.
        u = (-b9 * pow(slope, -1, modulus)) % modulus
        b, remainder = divmod(b9 + slope * u, modulus)
        check(remainder == 0, "refinement does not produce even shortcuts")
        refined = r + MODULUS * u
        tail_budget = budget - (k + odd)
        count = 0
        for t in range(size, 2 * size):
            endpoint = b + slope * t
            hit = meets_tree(endpoint, tail_budget, depth, tree)
            check(hit == direct_hit(endpoint, tail_budget), "endpoint replay disagrees")
            if t in (size, 2 * size - 1):
                seed = refined + (t << k)
                observed_word, after_nine = shortcut_prefix(seed)
                check(observed_word == word and after_nine == endpoint * modulus,
                      "full seed disagrees with the prescribed prefix")
                check(direct_hit(seed, budget) == hit, "full seed deadline disagrees")
            count += hit
        counts[r] = count
    worst = min(counts.values())
    worst_residues = "/".join(str(r) for r in residues if counts[r] == worst)
    print(width, k, budget, size, sum(counts.values()), size * len(residues),
          worst, worst_residues, sep=",")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--widths", type=int, nargs="+", default=[14, 16, 18],
                        help="dyadic cutoff exponents, each at least 9")
    parser.add_argument("--factor", type=int, default=7,
                        help="ordinary-step allowance per cutoff bit")
    parser.add_argument("--tree-depth", type=int, default=24,
                        help="depth of inverse tree for the forward/reverse join")
    parser.add_argument("--deep-widths", type=int, nargs="+", default=[],
                        help="also test each word followed by even shortcuts in these shells")
    args = parser.parse_args()
    if min(args.widths) < WIDTH or min(args.factor, args.tree_depth) < 0:
        parser.error("widths must be at least 9 and factor and tree depth nonnegative")
    if any(w < 1 or w - (w - 1).bit_length() < WIDTH for w in args.deep_widths):
        parser.error("deep shell widths must leave at least nine prescribed bits")

    lower, upper = lower_certificate(), upper_certificate()
    check(lower == upper, "lower and upper bounds differ")
    words = [shortcut_prefix(r)[0] for r in range(MODULUS)]
    check(len(set(words)) == MODULUS, "parity table is not a permutation")
    residues = [r for r, word in enumerate(words) if word in EXCEPTIONS]
    tree = inverse_ball(args.tree_depth)
    print(f"Certified minimum {lower}/512; strict rank off these words for n >= 12825")
    print(f"Ordinary inverse tree: depth {args.tree_depth}, {len(tree)} nodes")
    results = [
        census(range(1, (1 << w) + 1), lambda _: args.factor * w,
               args.tree_depth, tree) for w in args.widths
    ]
    top = 1 << max(args.widths)
    band = range(top // 2, top)
    seed_counts = census(band, lambda n: (n ** args.factor).bit_length() - 1,
                         args.tree_depth, tree)
    columns = ["residue", "temporal_word"] + [f"fast_2^{w}" for w in args.widths]
    print(",".join(columns + ["fast_seed_band"]))
    for r in residues:
        temporal_word = format(words[r], "09b")[::-1]
        print(",".join([str(r), temporal_word] + [str(c[r]) for c in results + [seed_counts]]))
    print("width,deadline,per_class,exceptional_fast,exceptional_total,all_fast,all_total")
    for width, counts in zip(args.widths, results):
        per_class = 1 << (width - WIDTH)
        print(width, args.factor * width, per_class, sum(counts[r] for r in residues),
              len(residues) * per_class, sum(counts), 1 << width, sep=",")
    eligible = sum(n % MODULUS in residues for n in band)
    print(f"Seed band [{band.start},{band.stop}), ordinary deadline 2^steps <= n^{args.factor}")
    print(f"Exceptional fast {sum(seed_counts[r] for r in residues)}/{eligible}; "
          f"all fast {sum(seed_counts)}/{len(band)}")
    if args.deep_widths:
        print("deep_width,k,deadline,per_class,fast,total,worst_fast,worst_base_residues")
        for width in args.deep_widths:
            deep_refinements(width, residues, args.tree_depth, tree)


if __name__ == "__main__":
    main()
