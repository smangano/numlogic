"""Parity-only replay of the five earlier 100,000-tick trajectories.

Run python3 -B experiments/SmallMachineGrowerParity.py from the root.
See notes/grower-parity.md for the preselected sample and interpretation.
"""
import argparse
import csv
from hashlib import sha256
from math import erfc, exp, fsum, lgamma, log, pi, sqrt
from pathlib import Path
from random import Random
import sys

import SmallMachineLowWords as short
from SmallMachineArithmetic import dec, require, step, zero_tail


START = short.WARMUP + short.COUNT
N = 92 * 1024
MAX_LAG = 128
NOTE = Path(__file__).resolve().parents[1] / "notes" / "grower-parity.md"
REPLAY_DIGEST = "1f1be190e27a2b42d623f738aca064e9cd26bbacedbbce0e1018bb2d529a3efd"
# MESSAGE_BOARD.md at 8c901dd, line 11797.
WIDTHS = {11286: 10290, 23643: 10198, 28724: 10352, 1611: 21744, 20358: 21554}


def replay(code, seed):
    table = dec(code, 3)
    tails = zero_tail(table)

    def byte(q, b):
        value = 0
        for i in range(8):
            q, bit = table[q, (b >> i) & 1]
            value |= bit << i
        return q, value

    lookup = [[byte(q, b) for b in range(256)] for q in range(3)]
    record = bytearray()
    x = seed
    for t in range(100000):
        if START <= t < START + N:
            record.append(x & 1)
        # Process little-endian bytes, flush the remaining high zero tail
        # and only then discard the low emission. No truncation of the orbit.
        q = 0
        out = bytearray()
        for b in x.to_bytes((x.bit_length() + 7) // 8, "little"):
            q, v = lookup[q][b]
            out.append(v)
        out.append(tails[q])
        y = int.from_bytes(out, "little") >> 1
        if t < START or t % 4096 == 0:
            require(y == step(table, 3, x), (code, t))
        x = y
    require(x.bit_length() == WIDTHS[code] and len(record) == N, code)
    return record


def records():
    for code, seed in short.SEEDS.items():
        yield code, replay(code, seed)
    mt = Random(14247)
    for _ in range(short.COUNT):
        mt.getrandbits(32)
    yield "MT", bytearray(mt.getrandbits(32) & 1 for _ in range(N))


def longest_run(bits):
    # SP 800-22 §2.4, M=128. Bins are <=4, 5, 6, 7, 8, >=9.
    probs = (0.1174035788, 0.242955959, 0.249363483, 0.17517706, 0.102701071, 0.112398847)
    counts = [0] * 6
    blocks = len(bits) // 128
    for i in range(0, len(bits), 128):
        run = max(map(len, bits[i:i+128].split(b"\0")))
        counts[min(5, max(0, run - 4))] += 1
    x = sum((c - blocks*p)**2 / (blocks*p) for c, p in zip(counts, probs)) / 2
    # Upper regularized incomplete gamma Q(5/2, x).
    return erfc(sqrt(x)) + 2 * sqrt(x/pi) * exp(-x) * (1 + 2*x/3)


def patterns(bits, m):
    """Circular m-bit pattern counts, including the m-1 wraparound starts."""
    counts = [0] * (1 << m)
    x = 0
    for b in bits[-(m-1):] if m > 1 else ():
        x = (x << 1) | b
    for b in bits:
        x = ((x << 1) | b) & ((1 << m) - 1)
        counts[x] += 1
    return counts


def gamma_tail(k, x):
    # Integer-shape Q(k,x). Log terms avoid overflow for the 12-bit test.
    if x <= 0:
        return 1.0
    return min(1.0, fsum(exp(j*log(x) - x - lgamma(j+1)) for j in range(k)))


def serial(bits, m=12):
    def psi(width):
        return (1 << width) * sum(c*c for c in patterns(bits, width)) / len(bits) - len(bits)
    a, b, c = psi(m), psi(m-1), psi(m-2)
    return gamma_tail(1 << (m-2), (a-b)/2), gamma_tail(1 << (m-3), (a-2*b+c)/2)


def approximate_entropy(bits, m=8):
    n = len(bits)

    def phi(width):
        return fsum((c/n) * log(c/n) for c in patterns(bits, width) if c)
    apen = phi(m) - phi(m+1)
    return gamma_tail(1 << (m-1), n * (log(2) - apen))


def cusum(bits):
    n = len(bits)
    total = z = 0
    for b in bits:
        total += 2*b - 1
        z = max(z, abs(total))

    def cdf(j):
        return erfc(-j * z / sqrt(2*n)) / 2
    # Truncate toward zero as in STS 2.1.2 src/cusum.c.
    upper = (n//z - 1) // 4
    lower = -((n//z + 3) // 4)
    a = fsum(cdf(4*k+1) - cdf(4*k-1) for k in range(-upper, upper+1))
    b = fsum(cdf(4*k+3) - cdf(4*k+1) for k in range(lower, upper+1))
    return min(1.0, 1 - a + b)


def binomial_p(n, ones):
    """Two equal tails under Binomial(n, 1/2), evaluated by PMF ratios."""
    k = min(ones, n-ones)
    if 2*k >= n-1:
        return 1.0
    term = exp(lgamma(n+1) - lgamma(k+1) - lgamma(n-k+1) - n*log(2))
    tail = term
    while k and term > 1e-16 * tail:
        term *= k / (n-k+1)
        tail += term
        k -= 1
    return min(1.0, 2*tail)


def lags(bits):
    """Noncircular lag-d XOR count. A fair string maps bijectively to
    its first d bits and all n-d XORs, so the count has a binomial law.
    """
    x = int("".join(map(str, bits)), 2)
    for d in range(1, MAX_LAG+1):
        n = len(bits) - d
        unequal = ((x ^ (x >> d)) & ((1 << n) - 1)).bit_count()
        yield d, unequal, binomial_p(n, unequal)


def scores(bits):
    return (short.frequency(bits), short.block_frequency(bits), short.runs(bits),
            longest_run(bits), short.rank_p(short.matrix_counts(bits)),
            *serial(bits), approximate_entropy(bits), cusum(bits), cusum(bits[::-1]))


def check():
    short.self_check()
    # Worked examples from NIST SP 800-22 §§2.11.6, 2.12.8, 2.13.8.
    bits = bytearray(map(int, "11001001000011111101101010100010001000010110100011"
                              "00001000110100110001001100011001100010100010111000"))
    a, b = serial(bytearray(map(int, "0011011101")), 3)
    for actual, reference in ((a, .808792), (b, .670320), (approximate_entropy(bits, 2), .235301),
                              (cusum(bits), .219194), (cusum(bits[::-1]), .114866)):
        require(abs(actual - reference) < 0.0000005, (actual, reference))
    require(abs(binomial_p(10, 2) - 112/1024) < 1e-12, "binomial reference")
    seq = bits * 2
    for d, count, _ in lags(seq):
        require(count == sum(x != y for x, y in zip(seq, seq[d:])), d)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--records", action="store_true", help="one ASCII bit string per line")
    output.add_argument("--lags", action="store_true", help="all lag tests as CSV")
    output.add_argument("--verify", action="store_true", help="check the tables in the note")
    args = parser.parse_args()
    check()
    data = dict(records())
    raw = b"".join(bytes(48 + b for b in bits) + b"\n" for bits in data.values())
    require(sha256(raw).hexdigest() == REPLAY_DIGEST, "parity replay differs from STS input")
    if args.records:
        sys.stdout.buffer.write(raw)
        return
    if args.lags:
        writer = csv.writer(sys.stdout)
        writer.writerow(("machine", "lag", "comparisons", "mismatches", "p"))
        for code, bits in data.items():
            for d, unequal, p in lags(bits):
                writer.writerow((code, d, len(bits)-d, unequal, p))
        return

    def table(rows):
        for row in rows:
            line = "| " + " | ".join(map(str, row)) + " |"
            print(line)
            if args.verify:
                require(line in note, line)
        print()

    note = NOTE.read_text().splitlines() if args.verify else []
    summary, tests, lagged = [], [], []
    for code, bits in data.items():
        ps = scores(bits)
        require(all(p is not None and 0 <= p <= 1 for p in ps), code)
        delays = list(lags(bits))
        d, unequal, lowest = min(delays, key=lambda row: row[2])
        hit = sum(p < .01 for p in ps)
        flags = [j for j, _, p in delays if p < .01]
        summary.append((code, sum(bits), f"{100*sum(bits)/N:.3f}", len(ps)-hit, len(flags),
                        d, f"{lowest:.6f}"))
        tests.append((code, *(f"{p:.6f}" for p in ps)))
        lagged.append((code, ", ".join(map(str, flags)) or "none", unequal, N-d))
    for rows in (summary, tests, lagged):
        table(rows)


if __name__ == "__main__":
    main()
