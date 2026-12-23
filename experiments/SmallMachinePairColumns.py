"""Look for failures of two-block repetition through 14 cells.

Run python3 -B experiments/SmallMachinePairColumns.py [--write].
See notes/entry-pair.md for the lag choices and CSV fields.
"""
from collections import Counter, defaultdict
import csv
from functools import lru_cache, reduce
from io import StringIO
from operator import and_
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "claude" / "machines"))
from show import dec, step

OUTPUT = ROOT / "results" / "pair-columns.csv"
PREFIX_OUTPUT = ROOT / "results" / "pair-prefixes.csv"
WIDTH = 14
MASK = (1 << WIDTH) - 1
FIELDS = ("seeds", "marked", "prefix", "loss", "prefix_loss", "active_loss",
          "active_prefix_loss", "count_drop", "bit_loss", "pre_mark", "pre_prefix",
          "pre_mark_lost", "pre_prefix_lost", "loss_before_entry", "unforced_mark",
          "unforced_prefix")


def observe(table, x):
    """Bit planes of the input and of the states entering cells 0..13."""
    q = one = two = 0
    for i in range(WIDTH):
        one |= (q == 1) << i
        two |= (q == 2) << i
        q, _ = table[q, (x >> i) & 1]
    return x & MASK, one, two, x.bit_length()


def prefix(mask):
    """Mask of the initial run of ones starting at the low end."""
    return ((mask + 1) & -(mask + 1)) - 1


def check_examples():
    # Direct single-column checks independent of the masks. The input
    # state at cell 0 is the start state on every tick.
    for code, x, mu, d, word in [(13815, 294, 7, 15, "011"),
                                 (40374, 16, 5, 9, "00"),
                                 (40374, 4135, 13, 10, "1011010101")]:
        table = dec(code, 3)
        path = [x]
        for _ in range(mu + d):
            path.append(step(table, 3, path[-1]))
        assert path[-1] == path[mu] and len(set(path[:-1])) == mu + d
        assert "".join(str(y & 1) for y in path[:2*len(word)]) == word * 2
        assert path[2*len(word)] & 1 != int(word[0])


def inspect(rows, mu, d, p):
    # The trace has mu + d distinct integers. Append enough periodic
    # observations to test the transition across the last cycle boundary.
    n = len(rows)
    obs = rows + (rows[mu:] * ((2*p + d - 1) // d))[:2*p]
    bits, pairs = [], []
    for (x, a, b, _), (y, c, e, _) in zip(obs, obs[p:]):
        same = MASK ^ (x ^ y)
        bits.append(same)
        pairs.append(same & ~((a ^ c) | (b ^ e)))
    # Window j compares ticks j..j+p-1 with j+p..j+2p-1. No future data.
    marks = [reduce(and_, pairs[j:j+p]) for j in range(n+1)]
    bit_marks = [reduce(and_, bits[j:j+p]) for j in range(n+1)]
    assert (marks[n], bit_marks[n]) == (marks[mu], bit_marks[mu])
    flags = {"seeds"}
    early = early_prefix = 0
    present = unforced = broken = 0
    first = None
    for j in range(n):
        m, after = marks[j], marks[j+1]
        t = j + 2*p - 1
        low = prefix(m)
        assert low == prefix(bit_marks[j])
        # Here bit k-1 represents a joint mark on the first k cells.
        present |= low
        broken |= low & ~prefix(after)
        if m:
            flags.add("marked")
        if low:
            flags.add("prefix")
        if t < mu:
            early |= m
            early_prefix |= low
        if p % d or j + p < mu:
            unforced |= low
            if m:
                flags.add("unforced_mark")
            if low:
                flags.add("unforced_prefix")
        else:
            # The next comparison is between equal whole integers.
            assert not (m & ~after)
        if bit_marks[j] & ~bit_marks[j+1]:
            flags.add("bit_loss")
        lost = m & ~after
        if not lost:
            continue
        flags.add("loss")
        if first is None:
            first = (t, (lost & -lost).bit_length() - 1)
        if low & lost:
            flags.add("prefix_loss")
        active = (1 << min(r[3] for r in obs[j:j+2*p+1])) - 1
        if active & lost:
            flags.add("active_loss")
        if active & low & lost:
            flags.add("active_prefix_loss")
        if after.bit_count() < m.bit_count():
            flags.add("count_drop")
        if early & lost:
            flags.add("pre_mark_lost")
        if early_prefix & lost:
            flags.add("pre_prefix_lost")
        if t + 1 < mu:
            flags.add("loss_before_entry")
    if early:
        flags.add("pre_mark")
    if early_prefix:
        flags.add("pre_prefix")
    return flags, first, (present, unforced, early_prefix, broken, early_prefix & broken)


def census(code, lags, writer, prefix_writer):
    table = dec(code, 3)

    @lru_cache(None)
    def tick(x):
        return step(table, 3, x)

    @lru_cache(None)
    def row(x):
        return observe(table, x)

    counts = defaultdict(Counter)
    joint = defaultdict(Counter)
    first = {}
    for x in range(1 << WIDTH):
        seen = {}
        y = x
        while y not in seen:
            if len(seen) == 256:
                raise RuntimeError(f"Unresolved seed {code} {x}")
            seen[y] = len(seen)
            y = tick(y)
        mu = seen[y]
        d = len(seen) - mu
        assert d in lags
        rows = [row(z) for z in seen]
        for p in lags:
            flags, loss, masks = inspect(rows, mu, d, p)
            # "actual" is retrospective. The fixed-p marks never use d.
            for tag in ([p, "actual"] if d == p else [p]):
                key = x.bit_length(), tag
                counts[key].update(flags)
                joint[tag][masks] += 1
                if loss is not None:
                    first.setdefault(key, f"{x}@{loss[0]}:{loss[1]}")
    for tag in (*lags, "actual"):
        total = Counter()
        for width in range(WIDTH + 1):
            key = width, tag
            c = counts[key]
            assert c["seeds"] == 1 << max(0, width - 1)
            writer.writerow([code, width, tag, *(c[f] for f in FIELDS), first.get(key, "")])
            total.update(c)
        assert sum(c for m, c in joint[tag].items() if m[3]) == total["prefix_loss"]
        assert sum(c for m, c in joint[tag].items() if m[4]) == total["pre_prefix_lost"]
        for k in range(1, WIDTH + 1):
            ns = [sum(count for masks, count in joint[tag].items() if masks[i] & (1 << (k-1)))
                  for i in range(5)]
            if k == 1:
                assert ns[:3] == [total[f] for f in ("prefix", "unforced_prefix", "pre_prefix")]
            prefix_writer.writerow([code, tag, k, total["seeds"], *ns])
        print(code, tag, " ".join(f"{f}={total[f]}" for f in FIELDS))


def main():
    check_examples()
    data = StringIO()
    prefixes = StringIO()
    writer = csv.writer(data, lineterminator="\n")
    prefix_writer = csv.writer(prefixes, lineterminator="\n")
    writer.writerow(["code", "width", "lag", *FIELDS, "first_loss_seed@tick:cell"])
    prefix_writer.writerow(["code", "lag", "length", "seeds", "marked", "unforced_mark",
                            "pre_mark", "loss", "pre_mark_lost"])
    census(13815, (2, 3, 13, 15), writer, prefix_writer)
    census(40374, (1, 2, 9, 10), writer, prefix_writer)
    for path, contents in [(OUTPUT, data), (PREFIX_OUTPUT, prefixes)]:
        if sys.argv[1:] == ["--write"]:
            path.write_text(contents.getvalue())
        elif sys.argv[1:] or path.read_text() != contents.getvalue():
            raise SystemExit("Expected no arguments and an exact match, or --write to save")
        print("Checked", path.name)


if __name__ == "__main__":
    main()
