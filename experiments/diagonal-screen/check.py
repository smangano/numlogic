"""Check the odd-level window-price exclusions using only Python integers.

Each CSV row is (positive seed, source level, positive multiplicity).
The diagonal words are reconstructed from ordinary ticks of the scanner.
No diagonal transition routine or optimization package is used here.
"""

from collections import Counter
import csv
from pathlib import Path
from random import Random

HERE = Path(__file__).resolve().parent
QUIET = {1494: 0, 14031: 4}  # encoded (state, bit) in the native state numbering


def levels(code, seed, last):
    """Fill level s at tick t using bit s - 2*t and its actual incoming state."""
    table = [code // 6**j % 6 for j in range(6)]
    grid = [bytearray() for _ in range(last + 1)]
    x = seed
    for t in range(last // 2 + 1):
        q = raw = 0
        # Compute the whole tick even when the level only uses its low cells.
        # Two zero inputs suffice to flush either of these tables.
        for k in range(max(x.bit_length() + 2, last - 2*t + 1)):
            cell = 2*q + ((x >> k) & 1)
            if 2*t + k <= last:
                grid[2*t + k].append(cell)
            q, out = divmod(table[cell], 2)
            raw |= out << k
        if 2*q != QUIET[code] or table[2*q] != 2*q:
            raise ValueError("Incomplete flush")
        x = raw >> 1
    quiet = bytes([QUIET[code]])
    return [bytes(row).lstrip(quiet) for row in grid]


def counts(word, k):
    if not word:
        return Counter()
    padded = b"^" * (k - 1) + word + b"$" * (k - 1)
    return Counter(padded[i:i+k] for i in range(len(padded) - k + 1))


def long_seeds():
    rng = Random(3)
    for _ in range(600):
        n = rng.randint(20, 100)
        yield rng.getrandbits(n) | (1 << (n-1))


def verify(code):
    path = HERE / f"{code}.csv"
    with path.open() as f:
        reader = csv.reader(f)
        if next(reader) != ["seed", "level", "multiplicity"]:
            raise ValueError("Bad certificate header")
        rows = [tuple(map(int, row)) for row in reader]

    net = {k: Counter() for k in range(1, 7)}
    words, seeds = set(), set()
    long = set(long_seeds())
    gain = 0
    previous = None
    for x, s, mult in rows:
        n = x.bit_length()
        if 0 < x < 2**14:
            span, step = 60, 2
        elif x in long:
            span, step = 600, 14
        else:
            raise ValueError(f"Seed outside sample: {x}")
        if not (s in range(n + n%2 + 1, n + span - 1, step) and mult > 0):
            raise ValueError(f"Bad source or multiplier at {x=}, {s=}")
        if x != previous:
            grid = levels(code, x, n + span)
            previous = x
        u, v = grid[s], grid[s + 2]
        if not u or u in words:
            raise ValueError(f"Empty or duplicate source at {x=}, {s=}")
        words.add(u)
        seeds.add(x)
        gain += mult * (len(v) - len(u))
        for k, total in net.items():
            difference = counts(v, k)
            difference.subtract(counts(u, k))
            for w, change in difference.items():
                total[w] += mult * change

    if gain <= 0:
        raise ValueError("No strict increase in aggregate length")
    for k, total in net.items():
        for w, change in total.items():
            if change < 0 or (change and (b"^" in w or b"$" in w)):
                raise ValueError(f"Unbalanced window {k=}, {w=}, {change=}")
        if sum(total.values()) != gain:
            raise ValueError(f"Unexpected total change at {k=}")
    print(f"{code}: {len(words)} transitions, {len(seeds)} seeds, up to {max(seeds).bit_length()} bits, "
          f"levels {min(s for _,s,_ in rows)}..{max(s for _,s,_ in rows)}")
    print(f"  K=1..6: boundary change zero, all interior changes >= 0, length gain {gain}")


if __name__ == "__main__":
    for machine in QUIET:
        verify(machine)
