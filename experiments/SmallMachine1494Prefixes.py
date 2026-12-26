"""Check three-bit separation of a cover of 24-letter prefixes on 1494.

Run python3 -B experiments/SmallMachine1494Prefixes.py from the repo root.
See notes/1494-windows.md for the reduction to this finite check and why
two-bit ties of prefixes need not extend to ties of complete columns.
"""
from itertools import combinations
from pathlib import Path
import sys

from SmallMachineArithmetic import require

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "claude/review/checks/merged-search"))
from merged import TAB, step
import strip
import transfer

A, B, C = range(3)


def word(s):
    return bytes("ABC".index(q) for q in s)


def scan(q, x):
    """One complete scanner, with no dropped bit. Flush until the state is A."""
    y = i = 0
    while q or x:
        z, q = TAB[q][x % 256]
        y |= z << i
        x >>= 8
        i += 8
    return y


def stack(w, x):
    for q in w:
        x = scan(q, x)
    return x


def initial(m):
    """U(m-1), including the final A. Each bit adds a new start state."""
    words = {bytes([A])}
    for _ in range(m - 1):
        words = {step(w, b) for w in words for b in (0, 1)}
    return words


def cover(m):
    """Close the m-letter set under both one-cell moves, keeping m fixed."""
    words = initial(m)
    todo = list(words)
    while todo:
        w = todo.pop()
        for b in (0, 1):
            v = step(w, b)[:-1]
            if v not in words:
                words.add(v)
                todo.append(v)
    return words


def gaps(w):
    last = None
    for i, q in enumerate(w):
        if q != A:
            if last is not None and (i - last) % 3 != q:
                return False
            last = i
    return True


def shape(u, v):
    i = next(i for i in range(len(u)) if u[i] != v[i])
    return ((u[i] == C and v.startswith(bytes([A, C]), i)) or
            (v[i] == C and u.startswith(bytes([A, C]), i)))


def separate(words):
    """Keep every two-bit collision, then compare *all* pairs in each bucket."""
    buckets = {}
    for w in words:
        key = tuple(stack(w, t) for t in range(4))
        buckets.setdefault(key, []).append(w)
    ties = bad = 0
    for group in buckets.values():
        for u, v in combinations(group, 2):
            ties += 1
            bad += not shape(u, v)
            require(any(stack(u, t) != stack(v, t) for t in range(4, 8)), (u, v))
    print("Length, cover size, two-bit pairs, shape violations, three-bit pairs:",
          len(next(iter(words))), len(words), ties, bad, 0)
    return ties, bad


def example(u, v, expected):
    require(gaps(u) and gaps(v) and not shape(u, v), (u, v))
    for w in (u, v):
        values = [stack(w, t) for t in range(5)]
        require(values == [transfer.stack(w, t) for t in range(5)], (w, values))
        require(values[:4] == expected, (w, values))
    require(stack(u, 4) != stack(v, 4), (u, v))
    print(len(u), "letters, common answers", expected, "split at 4:", stack(u, 4), stack(v, 4))


def main():
    transfer.load(1494)
    require(all(scan(q, x) == transfer.scan(q, x) for q in range(3) for x in range(256)),
            "byte scan differs from the base-six table")
    short = cover(14)
    require(short == {bytes(w) for w in strip.closure(strip.U(13))}, "closure mismatch")
    a, b = word("ACBACACBBBBBAA"), word("ACBACBBACACBAC")
    example(a, b, [1, 2, 29863, 44])
    require(a not in short and b not in short, "unexpected 14-letter factor")

    u, v = word("BBBAAAACACAAABACAC"), word("BBBAAAACACAAAAAABA")
    example(u, v, [2488, 8105, 2, 119675])
    for x, prefix in ((15071647, u), (15004626, v)):
        w = bytes([A])
        for i in range(24):
            w = step(w, (x >> i) & 1)
        require(w.startswith(prefix), (x, w))
    # At widths 18..23 the second prefix cannot occur. From width 24
    # onward any common tail must start with six As, by the last events.
    require(u[-1] == C and v[-2:] == bytes([B, A]), (u, v))
    prefixes = initial(18)
    for n in range(18, 24):
        prefixes = {step(w, b)[:-1] for w in prefixes for b in (0, 1)}
        require(v not in prefixes, ("unexpected second prefix", n))
    medium = cover(18)
    require(len(medium) == 26981 and separate(medium) == (10, 1), "18-letter check failed")
    long = cover(24)
    require(len(long) == 339101 and v + bytes(6) not in long, "24-letter check failed")
    require(separate(long) == (19, 4), "unexpected count of 24-letter ties")


if __name__ == "__main__":
    main()
