"""Check the diagonal window-price exclusions using only Python integers.

Each CSV row is (positive seed, source level, positive multiplicity).
The diagonal words are reconstructed from ordinary ticks of the scanner.
No diagonal transition routine or optimization package is used here.
"""

from collections import Counter, defaultdict
import csv
from pathlib import Path
from random import Random

HERE = Path(__file__).resolve().parent
QUIET = {1494: 0, 14031: 4}  # encoded (state, bit) in the native state numbering


def levels(code, seed, requested):
    """Fill level s at tick t using bit s - 2*t and its actual incoming state."""
    table = [code // 6**j % 6 for j in range(6)]
    quiet = bytes([QUIET[code]])
    # Cells above the flush stay quiet. Only store the levels in this proof.
    grid = {s: bytearray(quiet * (s//2 + 1)) for s in requested}
    x = seed
    for t in range(max(grid) // 2 + 1):
        q = raw = 0
        for k in range(x.bit_length() + 2):
            cell = 2*q + ((x >> k) & 1)
            s = 2*t + k
            if s in grid:
                grid[s][t] = cell
            q, out = divmod(table[cell], 2)
            raw |= out << k
        if 2*q != QUIET[code] or table[2*q] != 2*q:
            raise ValueError("Incomplete flush")
        x = raw >> 1
    return {s: bytes(row).lstrip(quiet) for s, row in grid.items()}


def counts(word, k):
    if not word:
        return Counter()
    padded = b"^" * (k - 1) + word + b"$" * (k - 1)
    return Counter(padded[i:i+k] for i in range(len(padded) - k + 1))


def long_seeds(seed=3, count=600):
    rng = Random(seed)
    for _ in range(count):
        n = rng.randint(20, 100)
        yield rng.getrandbits(n) | (1 << (n-1))


def verify(code, phase=None):
    late = phase is not None
    path = HERE / (f"{code}-{phase}.csv" if late else f"{code}.csv")
    long = set(long_seeds(5, 80) if late else long_seeds())
    by_seed = defaultdict(list)
    with path.open() as f:
        reader = csv.reader(f)
        if next(reader) != ["seed", "level", "multiplicity"]:
            raise ValueError("Bad certificate header")
        for row in reader:
            x, s, mult = map(int, row)
            n = x.bit_length()
            if late:
                sampled = 0 < x < 2**11 or x in long
                valid = sampled and s >= n + 301 and s % 2 == {"even": 0, "odd": 1}[phase]
            else:
                span, step = (60, 2) if n <= 14 else (600, 14)
                sampled = 0 < x < 2**14 or x in long
                valid = sampled and s in range(n + n%2 + 1, n + span - 1, step)
            if not valid or mult <= 0:
                raise ValueError(f"Bad source or multiplier in {path.name} at {x=}, {s=}")
            by_seed[x].append((s, mult))

    net = {k: Counter() for k in range(1, 7)}
    words, offsets = set(), []
    gain = 0
    for x, entries in by_seed.items():
        grid = levels(code, x, {j for s, _ in entries for j in (s, s+2)})
        for s, mult in entries:
            u, v = grid[s], grid[s + 2]
            if not u or u in words:
                raise ValueError(f"Empty or duplicate source at {x=}, {s=}")
            words.add(u)
            offsets.append(s - x.bit_length())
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
    print(f"{path.name}: {len(words)} transitions, {len(by_seed)} seeds, "
          f"source level minus bit width {min(offsets)}..{max(offsets)}")
    print(f"  K=1..6: boundary change zero, all interior changes >= 0, length gain {gain}")


if __name__ == "__main__":
    for machine in QUIET:
        verify(machine)
        verify(machine, "even")
        verify(machine, "odd")
