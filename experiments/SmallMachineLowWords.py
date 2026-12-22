"""Small statistical check on the five preselected growing trajectories.

Run python3 -B experiments/SmallMachineLowWords.py from the repository root.
NIST SP 800-22 Rev. 1a sections 2.1, 2.2, 2.3 and 2.5, plus a serial
test on pairs of low nibbles. This is not a full test suite.
"""
import argparse
from collections import Counter
import csv
from math import erfc, exp, factorial, prod, sqrt
from random import Random
import sys

from SmallMachineArithmetic import dec, require, step

# Same orbits as claude/review/table-reading/reversible.py, lines 70-77.
SEEDS = {11286: 11, 23643: 4, 28724: 2, 1611: 4, 20358: 10}
WARMUP = 1024
COUNT = 4096


def orbit(code, seed):
    table = dec(code, 3)
    x = seed
    for _ in range(WARMUP):
        x = step(table, 3, x)
    words = []
    for _ in range(COUNT):
        words.append(x)
        x = step(table, 3, x)
    require(min(x.bit_length() for x in words) >= 32, "window exceeds state")
    require(len(set(words)) == COUNT, "repeated full state in sample")
    # Test the scanner's one-bit lookahead against every adjacent pair.
    for width in (4, 16, 32):
        mask = (1 << width) - 1
        require(all((step(table, 3, a & mask) ^ b) & (mask >> 1) == 0
                    for a, b in zip(words, words[1:])), "prefix mismatch")
    return words


def frequency(bits):
    return erfc(abs(2 * sum(bits) - len(bits)) / sqrt(2 * len(bits)))


def block_frequency(bits, blocks=64):
    # For an even number of blocks the chi-square tail is a finite sum.
    size = len(bits) // blocks
    require(blocks % 2 == 0 and len(bits) == blocks * size, "block sizes")
    half_chi = sum((2 * sum(bits[i:i+size]) - size) ** 2
                   for i in range(0, len(bits), size)) / (2 * size)
    return exp(-half_chi) * sum(half_chi**j / factorial(j) for j in range(blocks // 2))


def runs(bits):
    n = len(bits)
    p = sum(bits) / n
    if abs(p - 0.5) >= 2 / sqrt(n):
        return None
    v = 1 + sum(a != b for a, b in zip(bits, bits[1:]))
    pq = p * (1 - p)
    return erfc(abs(v - 2 * n * pq) / (2 * sqrt(2 * n) * pq))


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return len(pivots)


def rank_p(counts):
    # Exact probabilities as in NIST STS 2.1.2 rank.c (before rounding).
    def probability(r):
        return 2.0**(-(32-r)**2) * prod((1 - 2.0**(i-32))**2 / (1 - 2.0**(i-r))
                                        for i in range(r))
    full, one = probability(32), probability(31)
    n = sum(counts)
    chi = sum((a - n*p)**2 / (n*p) for a, p in zip(counts, (full, one, 1-full-one)))
    return exp(-chi / 2)


def matrix_counts(bits):
    require(len(bits) >= 38912 and len(bits) % 1024 == 0, "matrix count")
    counts = [0, 0, 0]
    for i in range(0, len(bits) - 1023, 1024):
        rows = [sum(b << k for k, b in enumerate(bits[j:j+32]))
                for j in range(i, i+1024, 32)]
        counts[min(2, 32 - rank(rows))] += 1
    return tuple(counts)


def serial(words):
    # 2048 disjoint pairs, 256 bins. Expected count 8 in each bin.
    counts = Counter((a & 15, b & 15) for a, b in zip(words[::2], words[1::2]))
    expected = sum(counts.values()) / 256
    chi = sum((counts[i, j] - expected)**2 / expected for i in range(16) for j in range(16))
    return counts, chi


def self_check():
    # NIST SP 800-22 §§2.1.8, 2.2.8, 2.3.8 and 2.5.8.
    bits = list(map(int, "11001001000011111101101010100010001000010110100011"
                         "00001000110100110001001100011001100010100010111000"))
    for actual, reference in [(frequency(bits), 0.109599), (block_frequency(bits, 10), 0.706438),
                              (runs(bits), 0.500798), (rank_p((23, 60, 14)), 0.532069)]:
        require(abs(actual - reference) < 0.0000005, (actual, reference))
    basis = [1 << i for i in range(32)]
    require(rank(basis) == 32 and rank(basis[1:] + [6]) == 31, "rank")
    require(rank([0] * 32) == 0 and runs([0] * 100) is None, "degenerate inputs")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pairs", action="store_true", help="CSV data for the pair plot")
    args = parser.parse_args()
    self_check()
    control = Random(14247)
    samples = {code: orbit(code, seed) for code, seed in SEEDS.items()}
    samples["MT"] = [control.getrandbits(32) for _ in range(COUNT)]
    if args.pairs:
        writer = csv.writer(sys.stdout)
        writer.writerow(("code", "first", "second", "count"))
        for code, words in samples.items():
            counts, _ = serial(words)
            writer.writerows((code, i, j, counts[i,j]) for i in range(16) for j in range(16))
        return
    print("code bits ones% frequency block runs rank | ranks 32/31/lower")
    for width in (16, 32, 1):
        for code, words in samples.items():
            bits = [(x >> i) & 1 for x in words for i in range(width)]
            ranks = matrix_counts(bits) if width > 1 else None
            scores = (frequency(bits), block_frequency(bits), runs(bits),
                      rank_p(ranks) if ranks else None)
            print(code, width, f"{100*sum(bits)/len(bits):.3f}",
                  *("-" if p is None else f"{p:.5g}" for p in scores), "|",
                  "/".join(map(str, ranks)) if ranks else "-")
    print("code occupied chi2")
    for code, words in samples.items():
        counts, chi = serial(words)
        print(code, len(counts), chi)
    print("code next parity for low inputs 0, 1, 2, 3")
    for code in SEEDS:
        table = dec(code, 3)
        print(code, [step(table, 3, i) & 1 for i in range(4)])


if __name__ == "__main__":
    main()
