"""Reproduce the fixed PR 77 comparison. See orbit-lab/MACHINE-COMPARISONS.md.

From repository root: python3 -B experiments/TransientComparison.py --check
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256, shake_256
import io
from itertools import permutations
from pathlib import Path
import sys

from SmallMachineArithmetic import dec, step, zero_tail


ROOT = Path(__file__).resolve().parents[1] / "results" / "transients"
WIDTHS = (512, 1024)
COUNT = 32
LENGTH = 1024
SCANNERS = ("315", "13814", "14247", "29132", "29127", "20918",
            "1494", "14031", "1611", "20358", "11286", "23643", "28724")
MACHINES = ("7x/8", "3x+1", "3x-1") + SCANNERS
STATUSES = ("before", "overlap", "unresolved")
RATIOS = ("w2", "w16", "u2", "u16")


def require(test, message):
    if not test:
        raise ValueError(message)


def inputs():
    with (ROOT / "seeds.csv").open(newline="") as f:
        rows = list(csv.DictReader(f))
    seeds = {}
    for n in WIDTHS:
        for i in range(COUNT):
            label = f"numlogic/pr77/v2/{n}/{i}".encode("ascii")
            raw = shake_256(label).digest(n // 8)
            seeds[n, i] = int.from_bytes(raw, "big") | (1 << (n - 1))
    require(rows == [dict(n=str(n), i=str(i), seed_hex=hex(x))
                     for (n, i), x in seeds.items()], "seed manifest differs from design")
    require(len(set(seeds.values())) == len(rows), "duplicate seed")
    return seeds


@lru_cache(None)
def rule(name):
    if name == "7x/8":
        return lambda x: 7 * x // 8
    if name in ("3x+1", "3x-1"):
        sign = 1 if name == "3x+1" else -1
        return lambda x: (3 * x + sign) // 2 if x & 1 else x // 2
    require(name in SCANNERS, name)
    table = dec(int(name), 3)
    tail = zero_tail(table)

    # Byte composition as in SmallMachineGrowerParity.py. The whole high
    # zero tail must be emitted before removing the discarded bit.
    def byte(q, value):
        out = 0
        for j in range(8):
            q, bit = table[q, (value >> j) & 1]
            out |= bit << j
        return q, out

    lookup = [[byte(q, b) for b in range(256)] for q in range(3)]

    def tick(x):
        q = 0
        out = bytearray()
        for b in x.to_bytes((x.bit_length()+7)//8, "little"):
            q, v = lookup[q][b]
            out.append(v)
        out.append(tail[q])
        return int.from_bytes(out, "little") >> 1

    return tick


def orbit(tick, seed, cap):
    """Include X_0 and the first repeated state or the state at cap."""
    x = seed
    seen = {x: 0}
    path = [x]
    for j in range(1, cap+1):
        x = tick(x)
        path.append(x)
        if x in seen:
            return path, seen[x]
        seen[x] = j
    return path, None


def status(mu, first, end, deadline):
    if first is None or first > deadline:
        return "unresolved"
    return "before" if mu > end else "overlap"


def ratios(y, lags=(2, 16)):
    """Exact overlapping VR. Remove drift in integer units of 1/L."""
    length = len(y) - 1
    total = y[-1] - y[0]

    def squares(q):
        return sum((length * (b-a) - q * total)**2 for a, b in zip(y, y[q:]))

    s1 = squares(1)
    for q in lags:
        require(1 <= q < length, "invalid lag")
        yield (Fraction(squares(q) * length * (length-1),
                        (length-q+1) * q * (length-q) * s1) if s1 else None)


def window(states):
    widths = [x.bit_length() for x in states]
    # Multiply u(x) by one power of two common to the entire window.
    # Scaling cancels in the variance ratio. Avoid logarithms and floats.
    scale = max(widths)
    smooth = []
    for x, width in zip(states, widths):
        k = max(width-1, 0)
        smooth.append((k << scale) + (x << (scale-k)))
    changes = Counter(b-a for a, b in zip(widths, widths[1:]))
    above = longest = run = 0
    for w in widths[1:]:
        run = run+1 if w > widths[0] else 0
        above += int(run > 0)
        longest = max(longest, run)
    top = max(widths)
    return dict(
        initial_width=widths[0], growth=widths[-1]-widths[0],
        peak=top-widths[0], first_peak=widths.index(top),
        above=above, longest=longest, still_above=int(run > 0),
        steps=" ".join(f"{k}:{v}" for k, v in sorted(changes.items())),
        **dict(zip(RATIOS, (*ratios(widths), *ratios(smooth)))),
    )


def controls():
    """Stop on arithmetic, observation or tick errors, independently of results."""
    def ratio(d):
        y = [0]
        for v in d:
            y.append(y[-1]+v)
        return tuple(ratios(y, (1, 2)))

    d = (1, 1, -1, -1)
    require(ratio(d) == (1, 2) and ratio((1, -1, 1, -1)) == (1, 0), "example")
    require(ratio((3,)*4) == (None, None) and ratio((4, 4, 2, 2)) == ratio(d), "shift")
    require(sum(ratio(p)[1] for p in set(permutations(d))) == 6, "permutation mean")
    halving = lambda x: x // 2
    require(orbit(halving, 8, 4)[1] is None, "early halving repeat")
    require(orbit(halving, 8, 5) == ([8, 4, 2, 1, 0, 0], 4), "halving")
    require([status(4, 5, t, 5) for t in (3, 4)] == ["before", "overlap"], "entry edge")
    counter = lambda x: (x+1) % 256
    require(orbit(counter, 0, 128)[1] is None and orbit(counter, 0, 256)[1] == 0, "counter")
    require(status(0, 256, 32, 128) == "unresolved" and
            status(0, 256, 32, 256) == "overlap", "cycle beyond deadline")
    for seed in (1, 2):
        path, mu = orbit(rule("3x+1"), seed, 2)
        require(mu == 0 and set(path) == {1, 2} and len(path) == 3, "shortcut")
    for code in SCANNERS:
        table = dec(int(code), 3)
        tick = rule(code)
        for x in range(256):
            require(tick(x) == step(table, 3, x), (code, x))
    path, mu = orbit(rule("14247"), 4095, 53)
    require(mu is not None and mu <= 47 and len(path)-1-mu in (2, 6), "14247")
    require(orbit(rule("1494"), 11, 3) == ([11, 28, 58, 11], 0), "1494")


def measure(job):
    name, n, i, seed = job
    end = n + LENGTH
    path, mu = orbit(rule(name), seed, 16*n)
    steps = len(path)-1
    first = steps if mu is not None else None
    period = first-mu if first is not None else None
    minimum = hex(min(path[mu:-1])) if mu is not None else None
    if name in SCANNERS:
        table = dec(int(name), 3)
        for t in {0, n, end-1, steps-1}:
            if t < steps:
                require(step(table, 3, path[t]) == path[t+1], ("tick", name, n, i, t))
    outcome = status(mu, first, end, 16*n)
    if name == "7x/8":
        require(outcome == "before" and mu <= 6*n and period == 1, "descent")
    if name == "20918":
        require(first is None, "unexpected repeat on escape control")
    digest = sha256()
    for x in path:
        digest.update((hex(x)+"\n").encode("ascii"))
    row = dict(machine=name, n=n, i=i, ticks=steps,
               audit8=status(mu, first, end, 8*n), status=outcome, mu=mu,
               first=first, period=period, minimum=minimum, trace_sha256=digest.hexdigest())
    if outcome != "overlap":
        row.update(window(path[n:end+1]))
    return row

def median(values):
    ordered = sorted(x for x in values if x is not None)
    return ordered[(len(ordered)-1)//2] if ordered else None


def summarize(rows):
    """Use seed weights. Partition windows before any aggregation."""
    index = {(r["machine"], r["n"], r["i"]): r for r in rows}
    require(len(rows) == len(index) == len(MACHINES)*len(WIDTHS)*COUNT, "panel shape")
    timing, profiles, pairs = [], [], []
    for n in WIDTHS:
        for name in MACHINES:
            block = [index[name, n, i] for i in range(COUNT)]
            periods = Counter(r["period"] for r in block if r["period"] is not None)
            cycles = Counter(p for p, m in {(r["period"], r["minimum"]) for r in block}
                             if p is not None)
            counts = {f"{s}_{h}n": sum(r[field] == s for r in block)
                      for field, h in (("audit8", 8), ("status", 16)) for s in STATUSES}
            timing.append(dict(machine=name, n=n, seeds=COUNT, **counts,
                               ticks=sum(r["ticks"] for r in block),
                               median_entry=median(r["mu"] for r in block),
                               median_repeat=median(r["first"] for r in block),
                               period_seeds_cycles=" ".join(
                                   f"{p}:{periods[p]}:{cycles[p]}" for p in sorted(periods))))
            for s in ("before", "unresolved"):
                part = [r for r in block if r["status"] == s]
                if not part:
                    continue
                summary = dict(machine=name, n=n, status=s, count=len(part),
                               drift=Fraction(median(r["growth"] for r in part), LENGTH),
                               open_runs=sum(r["still_above"] for r in part))
                for h in (1, 2, 4, 8):
                    summary[f"reach{h}"] = sum(r["peak"] >= h for r in part)
                for key in ("peak", "first_peak", "above", "longest", *RATIOS):
                    summary[key] = median(r[key] for r in part)
                for key in ("w", "u"):
                    summary[key+"_defined"] = sum(r[key+"2"] is not None for r in part)
                profiles.append(summary)

        matched = [(index["1494", n, i], index["3x+1", n, i]) for i in range(COUNT)]
        for field, h in (("audit8", 8), ("status", 16)):
            for a in STATUSES:
                for b in STATUSES:
                    group = [(x, y) for x, y in matched if x[field] == a and y[field] == b]
                    entry = dict(n=n, audit=h*n, scanner_status=a, collatz_status=b, count=len(group))
                    if h == 16 and a == b == "before":
                        for key in RATIOS:
                            diffs = [x[key]-y[key] for x, y in group
                                     if x[key] is not None and y[key] is not None]
                            entry[key+"_difference"] = median(diffs)
                            entry[key+"_lower"] = sum(d < 0 for d in diffs)
                            entry[key+"_equal"] = sum(d == 0 for d in diffs)
                            entry[key+"_higher"] = sum(d > 0 for d in diffs)
                    pairs.append(entry)
    return {"observations": rows, "timing": timing, "profiles": profiles, "pairs": pairs}


def render(records):
    fields = dict.fromkeys(k for r in records for k in r)
    f = io.StringIO()
    out = csv.DictWriter(f, fieldnames=list(fields), lineterminator="\n")
    out.writeheader()
    for record in records:
        out.writerow({k: format(float(v), ".12g") if isinstance(v, Fraction) else v
                      for k, v in record.items()})
    return f.getvalue().encode("ascii")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--check", action="store_true", help="reproduce and compare all four CSVs")
    action.add_argument("--write", action="store_true", help="regenerate all four CSVs")
    action.add_argument("--controls", action="store_true", help="check calibration and seed list only")
    action.add_argument("--trace", nargs=3, metavar=("RULE", "WIDTH", "INDEX"),
                        help="print a replay as CSV, including the first repeat if present")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    seeds = inputs()
    controls()
    if args.controls:
        print(f"Controls passed, {len(seeds)} inputs verified.")
        return
    if args.trace:
        name, n, i = args.trace
        key = int(n), int(i)
        if name not in MACHINES or key not in seeds:
            parser.error("unknown machine, width or index")
        path, mu = orbit(rule(name), seeds[key], 16*key[0])
        out = csv.writer(sys.stdout, lineterminator="\n")
        out.writerow(["tick", "state_hex", "width", "entry"])
        for j, x in enumerate(path):
            out.writerow([j, hex(x), x.bit_length(), int(mu == j)])
        return
    jobs = [(name, n, i, seeds[n, i]) for n in WIDTHS for name in MACHINES for i in range(COUNT)]
    if args.jobs == 1:
        rows = list(map(measure, jobs))
    else:
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            rows = list(pool.map(measure, jobs))
    for label, records in summarize(rows).items():
        dest = ROOT / (label + ".csv")
        data = render(records)
        if args.write:
            dest.write_bytes(data)
        else:
            require(dest.read_bytes() == data, f"replay differs from {dest}")
        print(dest.name, len(records))
    print("Ticks:", sum(r["ticks"] for r in rows), "Status:", dict(Counter(r["status"] for r in rows)))


if __name__ == "__main__":
    main()
