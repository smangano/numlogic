"""Exact first returns for r = 8*k + 5 after the EOE crest prefix.

Run python3 -B experiments/CollatzTiltedFamily.py [--bits 18]. For 0 <= k < 2^bits,
the deadline is the bit length of X = (3^(8*k+6)-1)/8. A return at j
means 13 times the odd count through j is at most 7*j. A missed deadline
does not imply divergence. Only the Python standard library is needed.
"""

from argparse import ArgumentParser
from collections import Counter


def seed_low(k, width):
    """Dividing by eight costs three low bits of absolute precision."""
    return (pow(3, 8 * k + 6, 1 << (width + 3)) - 1) >> 3


def first_return(x, limit):
    """The first limit parities depend only on x modulo 2^limit."""
    balance = 0
    for j in range(1, limit + 1):
        if x & 1:
            balance += 6
            x = (3 * x + 1) >> 1
        else:
            balance -= 7
            if balance <= 0:
                return j
            x >>= 1
    return None


def direct(k):
    """Independent check from the full crest, including the three steps."""
    x = 3 ** (8 * k + 5) - 1
    for expected in (0, 1, 0):
        assert x % 2 == expected
        x = (3 * x + 1) // 2 if expected else x // 2
    assert x == (3 ** (8 * k + 6) - 1) // 8
    odds = 0
    for j in range(1, x.bit_length() + 1):
        odds += x % 2
        if 13 * odds <= 7 * j:
            return j
        x = (3 * x + 1) // 2 if x % 2 else x // 2
    return None


def at_deadline(k, low, width):
    # Since 3^2 > 2^3, X >= 2^(12*k+6). Increase precision only for
    # survivors, computing the exact width if the lower bound runs out.
    while width <= 12 * k + 7:
        j = first_return(low, width)
        if j is not None:
            return j
        width *= 2
        if width <= 12 * k + 7:
            low = seed_low(k, width)
    x = (3 ** (8 * k + 6) - 1) // 8
    return first_return(x, x.bit_length())


def ballot(last):
    """Counts of words starting OO that remain strictly above zero."""
    live = Counter({12: 1})
    yield 2, 1
    for j in range(3, last + 1):
        nxt = Counter()
        for h, n in live.items():
            nxt[h + 6] += n
            if h > 7:
                nxt[h - 7] += n
        live = nxt
        yield j, sum(live.values())


def check_words():
    """Check the parity bijection on several complete parameter intervals."""
    for t in (1, 5, 10, 13):
        for start in (0, 10**12 + 7):
            seen = set()
            for k in range(start, start + (1 << t)):
                x = seed_low(k, t + 2)
                word = 0
                for i in range(t + 2):
                    word |= (x & 1) << i
                    x = (3 * x + 1) >> 1 if x & 1 else x >> 1
                assert word & 3 == 3
                seen.add(word >> 2)
            assert len(seen) == 1 << t


def scan(bits):
    rows = 1 << bits
    width = 64
    mask = (1 << width) - 1
    low = seed_low(0, width)
    returns = Counter()
    records = []
    misses = []
    for k in range(rows):
        j = at_deadline(k, low, width)
        if k < 128:
            assert j == direct(k), k
        if j is None:
            # The ballot count ignores the width cutoff, even at small k.
            w = ((3 ** (8 * k + 6) - 1) // 8).bit_length()
            later = first_return(seed_low(k, max(4096, w)), max(4096, w))
            misses.append((k, w, later))
            j = later
        elif not records or j > records[-1][1]:
            records.append((k, j))
        if j is not None:
            returns[j] += 1
        # X(k+1) = 3^8 X(k) + (3^8 - 1)/8.
        low = (6561 * low + 820) & mask

    print(f"0 <= k < {rows}. Verified {min(rows, 128)} full-crest replays.")
    print("Misses (k, width, first return checked through at least 4096):", misses)
    print("Successive on-time records (k, first return):", records)
    print("Strict survival before applying the width cutoff (j, words, rows)")
    live = rows
    for j, count in ballot(min(20, bits + 2)):
        live -= returns[j]
        assert live == count * (rows >> (j - 2)), (j, live, count)
        if j in (2, 4, 8, 12, 15, 16, 20) or j == bits + 2:
            print(f"{j:2d} {count:8d} {live:10d}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, default=18)
    args = parser.parse_args()
    if args.bits < 0:
        parser.error("--bits must be nonnegative")
    check_words()
    scan(args.bits)
