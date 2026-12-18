"""Exact tests of the last-minimum reduction in CollatzBalancedRecord.lean.

For the saved table run python3 -B experiments/CollatzBalancedRecord.py --limit 4095.
The maximum is over a larger set than the reachable records. A failed
inequality is not a failure of descent. Only the standard library is used.
"""

from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import groupby
from sys import stdout, stderr
import csv


def step(x):
    return (3 * x + 1) // 2 if x & 1 else x // 2


def direct(x, limit):
    """Every prefix with strictly more odds than evens, stopping at first tie."""
    odds = 0
    for length in range(1, limit + 1):
        odds += x & 1
        if 2 * odds <= length:
            break
        yield 28 * odds - 15 * length, length
        x = step(x)


def table_entry(x, width):
    odds, minimum = 0, width
    peak, first = 0, 0
    for j in range(1, width + 1):
        odds += x & 1
        minimum = min(minimum, 2 * odds - j)
        score = 28 * odds - 15 * j
        if score > peak:
            peak, first = score, j
        x = step(x)
    return 2 * odds - width, score, peak, first, minimum, 3**odds, x


WIDTH = 12
MASK = (1 << WIDTH) - 1
TABLE = [table_entry(x, WIDTH) for x in range(1 << WIDTH)]


def peak_score(x, limit):
    """Lift blocks only when all intermediate balances stay positive."""
    balance = score = t = 0
    peak = when = 0
    while t + WIDTH <= limit:
        delta, gain, high, pos, low, mul, base = TABLE[x & MASK]
        if balance + low <= 0:
            break
        if score + high > peak:
            peak, when = score + high, t + pos
        balance += delta
        score += gain
        t += WIDTH
        x = mul * (x >> WIDTH) + base
    for _ in range(min(WIDTH, limit - t)):
        bit = x & 1
        balance += 2 * bit - 1
        if balance <= 0:
            break
        score += 28 * bit - 15
        t += 1
        if score > peak:
            peak, when = score, t
        x = step(x)
    return peak, when


def scan(m):
    power = 3**m
    count = power.bit_length() - 2
    # For larger u the candidate is 1. Its only admissible length is one.
    best, best_u, best_len = 13, 1, 1
    failures = 0
    false_candidate = (0, 0, 0, 0, 0, 0)
    for u in range(1, count + 1):
        # An odd input congruent to 1 mod 4 ties the balance on step two.
        if not (power >> (u + 1)) & 1:
            continue
        x = 2 * (power >> (u + 1)) + 1
        peak, length = peak_score(x, 5 * m)
        if peak > best:
            best, best_u, best_len = peak, u, length
        if peak <= 2 * m + 15:
            continue
        failures += 1
        # Recover the arithmetically allowed r and d, ignoring reachability.
        for score, j in direct(x, 5 * m):
            r, rem = divmod(u + j, 5)
            d = u + 2 * r - 2 * m
            if (not rem and 6 <= r <= m and d >= 1 and 2 * j > r + 2 * d
                    and score > 2 * m + 15 * d and x >= 2**r - 1):
                actual = 3**r - 1
                for _ in range(u):
                    actual = step(actual)
                if actual != x:
                    false_candidate = max(false_candidate, (r, m, u, j, d, score))
    return m, count, best, best_u, best_len, failures, false_candidate


def audit(limit):
    """Compare every entry at small widths with one-step evaluation."""
    for m in range(6, limit + 1):
        power = 3**m
        for u in range(1, power.bit_length() + 1):
            x = 2 * (power >> (u + 1)) + 1
            slow = max(direct(x, 5 * m), key=lambda v: v[0])
            assert slow == peak_score(x, 5 * m), (m, u, slow)
        x = power - 1
        odds = low = 0
        for t in range(5 * m):
            if 2 * odds - t <= low:
                low = 2 * odds - t
                if x & 1:
                    assert x == 2 * (3**(m + odds) >> (t + 1)) + 1
            odds += x & 1
            x = step(x)


def summary(rows):
    m, _, peak, u, length, _, _ = max(rows, key=lambda row: row[2])
    ratio = max(rows, key=lambda row: Fraction(row[2], 2 * row[0] + 15))
    return (rows[0][0], rows[-1][0], sum(v[1] for v in rows),
            sum(v[5] > 0 for v in rows), sum(v[5] for v in rows),
            max((v[0] for v in rows if v[5]), default=0),
            peak, m, u, length, ratio[2], 2 * ratio[0] + 15, ratio[0])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=512)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.limit < 6 or args.jobs < 1:
        parser.error("require --limit >= 6 and --jobs >= 1")
    audit(min(96, args.limit))
    indices = range(6, args.limit + 1)
    if args.jobs == 1:
        rows = list(map(scan, indices))
    else:
        with ProcessPoolExecutor(args.jobs) as pool:
            rows = list(pool.map(scan, indices, chunksize=8))
    out = csv.writer(stdout, lineterminator="\n")
    out.writerow(("first_m", "last_m", "windows", "failed_m", "failed_windows",
                  "last_failed_m", "peak", "peak_m", "peak_u", "peak_length",
                  "max_ratio_num", "max_ratio_den", "max_ratio_m"))
    for _, group in groupby(rows, key=lambda row: max(6, row[0].bit_length())):
        out.writerow(summary(list(group)))
    print("Largest false candidate (r,m,u,L,d,score):", max(v[6] for v in rows),
          file=stderr)
