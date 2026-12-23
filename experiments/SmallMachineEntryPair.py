"""Test high extensions of the worst 17-bit inputs of scanners 13815 and 40374.

python3 -B experiments/SmallMachineEntryPair.py [--write]
A finite adversarial search, not a bound for untested integers.
"""
from collections import Counter
import csv
from io import StringIO
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "claude" / "machines"))
from show import dec, step

OUTPUT = ROOT / "results" / "entry-pair.csv"
BASE = 17
LIMIT = 400
KEEP = 6


def reference(table, x):
    """Independent one-bit scan with zero tails from show.py."""
    seen = {}
    for i in range(x.bit_length() + 65):
        if x in seen:
            return seen[x], i - seen[x]
        seen[x] = i
        x = step(table, 3, x)
    return -1, 0


def run(binary, code, xs):
    raw = "".join(format(x, "b") + "\n" for x in xs).encode("ascii")
    lines = subprocess.check_output([str(binary), str(code)], input=raw).splitlines()
    if len(lines) != len(xs):
        raise ValueError("Short read from orbit helper")
    return [tuple(map(int, line.split())) for line in lines]


def high_words(k):
    top = 1 << (k - 1)
    if k <= 10:
        return set(range(top, 2 * top))
    # All periodic prefixes of periods 1..4 (written high first), plus
    # a leading 1 and zero fill, or two constant runs of equal-ish length.
    shared = {top, 2 * top - (1 << (k // 2))}
    for d in range(1, 5):
        for b in range(1 << (d - 1), 1 << d):
            shared.add(int((format(b, "b") * ((k + d - 1) // d))[:k], 2))
    if k == LIMIT - BASE:
        # At the endpoint sweep the interior position of an isolated one,
        # isolated zero or run boundary. Include every possible position.
        for j in range(k - 1):
            shared.update((top | (1 << j), 2 * top - 1 - (1 << j), 2 * top - (1 << j)))
    return shared


def candidates(k, shared, seed, prev, older):
    if k <= 10:
        return sorted(shared)
    top = 1 << (k - 1)
    group = set(shared)
    if k >= BASE:
        group.add(seed << (k - BASE))  # paste the attainer at both ends
    for h in prev:
        group.update((top | h, h << 1, (h << 1) | 1))
    # A 0 immediately below the new MSB would not be a width k-1 parent.
    group.update(top | h for h in older)
    return sorted(group)


def search(binary, code, slack, expected, writer):
    table = dec(code, 3)
    layer = range(1 << (BASE - 1), 1 << BASE)
    results = run(binary, code, layer)
    assert min(t for t, p in results) >= 0 and max(t for t, p in results) == BASE + slack
    seeds = [x for x, (t, p) in zip(layer, results) if t == BASE + slack]
    assert (len(seeds), min(seeds)) == expected
    check = [0, 1, 2, 3, 255, 256, 257, *seeds, *layer[::251]]
    assert run(binary, code, check) == [reference(table, x) for x in check]
    print(code, "worst bases", len(seeds), min(seeds), flush=True)

    prev = older = {x: [] for x in seeds}
    best_excess = -LIMIT
    total = 0
    for n in range(BASE + 1, LIMIT + 1):
        k = n - BASE
        shared = high_words(k)
        groups = {x: candidates(k, shared, x, prev[x], older[x]) for x in seeds}
        xs = [x | (h << BASE) for x, group in groups.items() for h in group]
        assert all(x.bit_length() == n for x in xs)
        results = run(binary, code, xs)
        worst = max(t for t, p in results)
        for x, (t, p) in zip(xs, results):
            if t < 0 or t > n + slack:
                assert reference(table, x) == (t, p)
                print("UNRESOLVED" if t < 0 else "VIOLATION", code, n, x, t, p)
                return False

        period_counts = Counter(p for _, p in results)
        witness = min(x for x, (t, _) in zip(xs, results) if t == worst)
        top_count = sum(t == worst for t, _ in results)
        # Keep a separate beam per original residue. Break ties by the
        # numerically smaller word for reproducibility.
        next_gen = {}
        off = 0
        for x, group in groups.items():
            scores = results[off:off + len(group)]
            ranked = sorted(zip(group, scores), key=lambda hp: (-hp[1][0], hp[0]))
            next_gen[x] = [h for h, _ in ranked[:KEEP]]
            off += len(group)
        older, prev = prev, next_gen

        assert all(p > 0 for p in period_counts)
        entry, period = reference(table, witness)
        assert (entry, period) == results[xs.index(witness)]
        writer.writerow([code, n, len(xs), worst, worst - n, top_count, witness, period,
                         " ".join(f"{p}:{cnt}" for p, cnt in sorted(period_counts.items()))])
        total += len(xs)
        best_excess = max(best_excess, worst - n)
        if n in (18, 27, 28, 60, LIMIT) or n % 100 == 0:
            print(code, "width", n, "max entry", worst, "period", period, "total", total,
                  "largest excess so far", best_excess, flush=True)
    return True


def main():
    data = StringIO()
    writer = csv.writer(data, lineterminator="\n")
    writer.writerow(["code", "width", "distinct", "max_entry", "max_entry_minus_width",
                     "at_max", "least_at_max", "period_of_least", "period_counts"])
    with TemporaryDirectory() as tmp:
        binary = Path(tmp) / "orbit"
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
                        str(Path(__file__).with_name("EntryPair.cpp")), "-o", str(binary)], check=True)
        ok = [search(binary, code, slack, expected, writer) for code, slack, expected in
              [(13815, 3, (47, 65552)), (40374, 4, (29, 81924))]]
    if not all(ok):
        raise SystemExit("Search stopped. Inspect witnesses above before writing results.")
    if sys.argv[1:] == ["--write"]:
        OUTPUT.write_text(data.getvalue())
    elif sys.argv[1:] or OUTPUT.read_text() != data.getvalue():
        raise SystemExit("Expected no arguments and an exact match, or --write to save")
    print("Checked", OUTPUT.name)


if __name__ == "__main__":
    main()
