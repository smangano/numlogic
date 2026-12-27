"""All unordered pairs at the six-bit cut of the N=14 safety problem.

Contract unmodified forward paths between exchanges. Breadth-first layers
count exchanges, not ticks. Every exchange keeps the entire high word.
"""

import argparse
import csv
import json
import subprocess
from collections import Counter
from functools import cache
from io import StringIO
from itertools import combinations
from pathlib import Path

from machine import tick
from verify_coarsening import TABLE, verify

DATA = Path(__file__).resolve().parents[2] / "results" / "rigidity1494"
WIDTH, CUT = 14, 6
CAPS = 19, 29
MASK = (1 << CUT) - 1
step = cache(tick)


def labels():
    """Read the saved proof and independently compare scanner columns."""
    cert = json.loads((DATA / "coarsened/n14.json").read_text())
    assert cert["n"] == WIDTH and verify(cert)["height"] == CAPS[0]
    messages, words = [], []
    for low in range(1 << CUT):
        node, column = 0, []
        for k in range(CUT):
            bit = (low >> k) & 1
            node = cert["layers"][k][node][bit]
            after = []
            for state in column + [0]:
                q, bit = TABLE[state][bit]
                after.append(q)
            column = after
        messages.append(node)
        words.append("".join("ABC"[q] for q in column))
    assert len(set(messages)) == len(set(words)) == len(set(zip(messages, words))) == 13
    return messages, words


def reachable():
    # One concrete seed and tick count for each actually reached row.
    origin = {}
    lows = [[] for _ in range(1 << CUT)]
    for seed in range(1 << WIDTH):
        x, ticks = seed, 0
        while x not in origin:
            assert x.bit_length() <= CAPS[0]
            origin[x] = (seed, ticks)
            lows[x & MASK].append(x)
            x, ticks = step(x), ticks + 1
    assert len(origin) == 19790 and max(origin).bit_length() == CAPS[0]
    return origin, lows


def literal(x):
    """Decode the original base-six table separately for witness replay."""
    q = out = i = 0
    while x or q:
        q, bit = TABLE[q][x % 2]
        out |= bit << i
        x //= 2
        i += 1
    return out >> 1


def replay(a, b, trace, cap):
    """Trace format is a seed and lengths of runs separated by exchanges."""
    seed, *runs = trace
    assert 0 <= seed < 1 << WIDTH and len(runs) > 1
    x = seed
    for i, ticks in enumerate(runs):
        if i:
            assert (x & MASK) in (a, b)
            x ^= a ^ b
        start = x
        for _ in range(ticks):
            assert x.bit_length() <= cap
            x = literal(x)
        yield start, ticks, x
    assert x.bit_length() > cap


def classify(a, b, origin, lows):
    # All paths before the first exchange are represented by origin.
    delta = a ^ b
    current = {x ^ delta: origin[x] for x in lows[a] + lows[b] if x ^ delta not in origin}
    # After d rounds, every row reachable with <= d exchanges has
    # already been walked forward, including the entire zero tail.
    # Seeing that row again adds no new successor or exchange.
    extra = set()
    exits = {}
    while current:
        following = {}
        for x, trace in current.items():
            ticks = 0
            while x not in origin and x not in extra:
                for c in CAPS:
                    if c not in exits and x.bit_length() > c:
                        exits[c] = (*trace, ticks)
                if CAPS[1] in exits:
                    return exits, None, None
                extra.add(x)
                if (x & MASK) in (a, b):
                    following.setdefault(x ^ delta, (*trace, ticks))
                x, ticks = step(x), ticks + 1
        current = following

    # For a successful merger check the actual finite inductive set.
    # The original set is already tick-closed and unaffected outside a,b.
    assert all(step(x) in origin or step(x) in extra for x in extra)
    for x in lows[a] + lows[b]:
        assert x ^ delta in origin or x ^ delta in extra
    for x in extra:
        if (x & MASK) in (a, b):
            assert x ^ delta in origin or x ^ delta in extra
    peak = max(CAPS[0], max(extra, default=0).bit_length())
    assert all((peak > c) == (c in exits) for c in CAPS)
    return exits, len(origin) + len(extra), peak


def sweep():
    messages, words = labels()
    origin, lows = reachable()
    for a, b in combinations(range(1 << CUT), 2):
        exits, size, peak = classify(a, b, origin, lows)
        row = dict(
            a=a, b=b, group_a=messages[a], group_b=messages[b], column_a=words[a], column_b=words[b]
        )
        for c in CAPS:
            path = exits.get(c, ())
            if path:
                assert messages[a] != messages[b]
                list(replay(a, b, path, c))
            row[f"forced{c}"] = int(bool(path))
            row[f"swaps{c}"] = len(path) - 2 if path else ""
            row[f"path{c}"] = " ".join(map(str, path))
        row.update(closed_rows=size, closed_height=peak)
        yield row


def table(rows):
    output = StringIO()
    writer = csv.DictWriter(output, fieldnames=rows[0], lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return output.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--compare", type=Path, help="independent check_pairs executable")
    parser.add_argument("--explain", nargs=2, type=int, metavar=("A", "B"))
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with Python assertions enabled")
    rows = list(sweep())
    assert len(rows) == 2016
    if args.compare:
        raw = subprocess.check_output([args.compare.resolve()], text=True)
        other = list(csv.DictReader(StringIO(raw)))
        assert len(other) == len(rows)
        for row, ref in zip(rows, other, strict=True):
            for field in ("a", "b", "forced19", "forced29"):
                assert row[field] == int(ref[field]), (field, row, ref)
        print("Independent closure agrees on all 4032 decisions.")
    path = DATA / "six-bit-pairs.csv"
    if args.write:
        path.write_text(table(rows))
    elif path.read_text() != table(rows):
        raise ValueError(f"replay differs from {path}")
    print("Already together:", sum(r["group_a"] == r["group_b"] for r in rows))
    for c in CAPS:
        forced = [r for r in rows if r[f"forced{c}"]]
        print(
            c,
            "bits:",
            len(forced),
            "forced, minimum exchanges:",
            dict(Counter(r[f"swaps{c}"] for r in forced)),
        )
    if args.explain:
        a, b = sorted(args.explain)
        if not 0 <= a < b <= MASK:
            parser.error("expected different six-bit prefixes")
        row = next(r for r in rows if (r["a"], r["b"]) == (a, b))
        print(row)
        for c in CAPS:
            trace = row[f"path{c}"]
            if trace:
                print(c, "bits, exchanges between lines:")
                for start, ticks, end in replay(a, b, tuple(map(int, trace.split())), c):
                    print(f"  {start} --{ticks} ticks--> {end}")
            else:
                print(c, "bits: safe together")


if __name__ == "__main__":
    main()
