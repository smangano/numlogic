"""Check necessary conditions on common endings of two-bit ties on 1494.

Run python3 -B experiments/SmallMachine1494Endings.py from the repository root.
Counts are unordered pairs of distinct words. The cover checks concern blocks
cut at their final difference. The complete-column checks include leading zeros.
"""
from itertools import combinations

from SmallMachine1494Prefixes import A, B, cover, gaps, stack, step, word
from SmallMachineArithmetic import require


def ties(words):
    """Refine partitions on probes 0..3. Retain every pair in a tied group."""
    groups = [words]
    for t in range(4):
        remaining = []
        for group in groups:
            buckets = {}
            for w in group:
                buckets.setdefault(stack(w, t), []).append(w)
            remaining.extend(g for g in buckets.values() if len(g) > 1)
        groups = remaining
    for group in groups:
        yield from combinations(group, 2)


def last_mark(w):
    return next((i for i in reversed(range(len(w))) if w[i] != A), None)


def gap_example():
    u, v = word("CACBACBBBACACACB"), word("CACBAAABBACACAAA")
    require(u[-1] != v[-1] and last_mark(u) - last_mark(v) == 3, (u, v))
    for tail in (b"", bytes([B])):
        a, b = u + tail, v + tail
        require(gaps(a) and gaps(b), (a, b))
        values = [stack(a, t) for t in range(4)]
        require(values == [stack(b, t) for t in range(4)], (a, b))
        print("Gap-only tie, length", len(a), "common answers", values)
    block = cover(16)
    require(u in block and v not in block and v[-10:] not in cover(10),
            "unexpected cover membership of the gap-only example")


def blocks():
    count = total = 0
    print("length cover pairs_differing_at_last_letter")
    for m in range(1, 25):
        words = cover(m)
        total += len(words)
        pairs = 0
        for u, v in ties(words):
            if u[-1] == v[-1]:
                continue
            i, j = last_mark(u), last_mark(v)
            # A common next mark would need the same distance modulo 3
            # from both these positions. Here their distance is always 1.
            require(i is not None and j is not None and abs(i - j) == 1,
                    ("last marks", m, u, v, i, j))
            pairs += 1
        count += pairs
        print(m, len(words), pairs, flush=True)
    require((total, count) == (987547, 21), ("cover totals", total, count))
    print("Cover totals:", total, "words,", count, "pairs")


def columns():
    words = {bytes([A])}
    count = total = 0
    print("width columns pairs min_ending_length max_ending_length")
    for n in range(1, 33):
        words = {step(w, b) for w in words for b in (0, 1)}
        total += len(words)
        lengths = []
        # The last A attached by step is the next start state. It is
        # outside the width-n column used in the Lean statement.
        for u, v in ties(w[:-1] for w in words):
            j = max(i for i in range(n) if u[i] != v[i])
            require(not any(u[j + 1:]), ("marked common ending", n, u, v))
            lengths.append(n - j - 1)
        expected = [] if n < 16 else [n - 3]
        if n in (22, 30):
            expected.insert(0, 16)
        require(sorted(lengths) == expected, ("ending lengths", n, lengths))
        count += len(lengths)
        print(n, len(words), len(lengths), min(lengths, default="-"),
              max(lengths, default="-"), flush=True)
    require((total, count) == (605238, 19), ("complete totals", total, count))
    print("Complete totals:", total, "columns,", count, "pairs")


if __name__ == "__main__":
    gap_example()
    blocks()
    columns()
