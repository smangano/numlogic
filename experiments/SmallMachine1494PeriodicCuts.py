"""Periodic cut experiment for 1494. Python 3, standard library only.

Each phase specifies the state entering the high part and the bit emitted
back down. Grow a finite strip from the cut down, one bit at a time.
Claude's cut.py uses a constant upper state and enumerates all low words.
Here we lift only surviving edges, keeping the low scanner state on each.
"""
from collections import Counter
from pathlib import Path
import subprocess

from SmallMachine1494Holdout import PERIOD_24
from SmallMachine1494Pairs import TABLE, scan

ROOT = Path(__file__).resolve().parents[1]
PARENT = 0x2c51ad79ef1bf331b4d6ca2f8b
LIMIT = 20


def orbit(seed, period):
    rows = [seed]
    for _ in range(period - 1):
        rows.append(scan(0, rows[-1]) >> 1)
    assert len(set(rows)) == period and scan(0, rows[-1]) >> 1 == seed
    return tuple(rows)


def segment(q, x, n, table=TABLE):
    out = 0
    for i in range(n):
        q, b = table[q][(x >> i) & 1]
        out |= b << i
    return q, out


def interface(rows, depth):
    high = tuple(x >> depth for x in rows)
    states = tuple(segment(0, x, depth)[0] for x in rows)
    raw = tuple(scan(q, u) for q, u in zip(states, high))
    assert tuple(y >> 1 for y in raw) == high[1:] + high[:1]
    return high, tuple((q, y & 1) for q, y in zip(states, raw))


def predecessors(table):
    pred = [[] for _ in table]
    for q, row in enumerate(table):
        for bit, (s, b) in enumerate(row):
            pred[s].append((bit, q, b))
    return pred


# edges[t] consists of (current bits, next bits, state at bottom,
# emission out of the bottom) at tick t modulo the schedule period.
def grow(edges, pred):
    return [[(2*x+bit, 2*y+b, r, e)
             for x, y, q, b in layer for bit, r, e in pred[q]]
            for layer in edges]


def prune(edges):
    """Remove sources and sinks. Nonempty iff a closed walk exists.
    Surviving edges can include paths between cycles.
    """
    while all(edges):
        src = [{x for x, _, _, _ in layer} for layer in edges]
        dst = [{y for _, y, _, _ in layer} for layer in edges]
        after = [[e for e in layer if e[0] in dst[t-1] and e[1] in src[(t+1) % len(edges)]]
                 for t, layer in enumerate(edges)]
        if all(len(a) == len(b) for a, b in zip(after, edges)):
            return after
        edges = after
    return []


def closed_blocks(edges):
    """With A at the bottom this is a partial function. Its pruned
    graph consists entirely of cycles. Include all period multiples.
    """
    exact = prune([[e for e in layer if e[2] == 0] for layer in edges])
    if not exact:
        return
    steps = [dict((x, y) for x, y, _, _ in layer) for layer in exact]
    assert all(len(d) == len(layer) for d, layer in zip(steps, exact))
    seen = set()
    for first in sorted(steps[0]):
        if first in seen:
            continue
        x = first
        blocks = []
        while x not in seen:
            seen.add(x)
            for f in steps:
                blocks.append(x)
                x = f[x]
        assert x == first
        yield tuple(blocks)


def strips(trace, limit=LIMIT, table=TABLE):
    pred = predecessors(table)
    edges = [[(0, 0, q, b)] for q, b in trace]
    for h in range(1, limit+1):
        edges = prune(grow(edges, pred))
        if not edges:
            break
        yield h, edges


def check_strip(rows, depth, trace, table=TABLE, limit=LIMIT):
    """Check a supplied witness, even when its full depth exceeds LIMIT.
    At each height verify that its strip is present, including both labels.
    """
    assert len(rows) % len(trace) == 0
    active = []
    for t, x in enumerate(rows):
        s, emitted = segment(0, x, depth, table)
        assert s == trace[t % len(trace)][0]
        y = rows[(t+1) % len(rows)] & ((1 << depth) - 1)
        assert y == (emitted | (trace[t % len(trace)][1] << depth)) >> 1
        active.append((x, y))
    reached = 0
    for h, edges in strips(trace, min(limit, depth), table):
        reached = h
        for t, (x, y) in enumerate(active):
            q, _ = segment(0, x, depth-h, table)
            v = (x >> (depth-h)) & ((1 << h)-1)
            edge = v, y >> (depth-h), q, table[q][v & 1][1]
            assert edge in edges[t % len(trace)]
    assert reached == min(limit, depth)


def controls_11286():
    """Nine known period-8 lifts, from Claude's tree.py 11286 138 8.
    For j <= 20 also rediscover the complete list including period 16.
    """
    import SmallMachine11286Boundary as baseline
    flat = baseline.table(11286)
    table = [flat[i:i+2] for i in (0, 2, 4)]
    high = baseline.cycle(flat, 138, 8)
    trace = [(0, b) for b in baseline.driver(flat, high)]
    seeds = (35545, 2274912, 145594370, 2329521260, 37272338875,
             4770859541468, 76333752658045, 4885336390188373, 4885360170464175)
    for seed in seeds:
        rows = baseline.cycle(flat, seed, 8)
        depth = seed.bit_length() - high[0].bit_length()
        assert tuple(x >> depth for x in rows) == high
        check_strip(rows, depth, trace, table)
    found = []
    for h, edges in strips(trace, LIMIT, table):
        for blocks in closed_blocks(edges):
            rows = tuple((high[t % 8] << h) + v for t, v in enumerate(blocks))
            i = rows.index(min(rows))
            assert baseline.cycle(flat, min(rows), len(rows)) == rows[i:] + rows[:i]
            found.append((h, len(rows), min(rows)))
    assert sorted(found) == [(8, 8, 35545), (14, 8, 2274912),
                             (20, 8, 145594370), (20, 16, 145594580)]
    print("11286: all nine period-8 witnesses replayed, four lifts through height 20")


def inputs():
    """One-based P and C labels follow the repository's two lists, in order."""
    lines = (ROOT / "claude/machines/cyc1494_k12_wide.txt").read_text().splitlines()
    seeds = [int(s.split()[-1], 16) for s in lines if "period 12 candidate" in s]
    sources = {}
    for key, period, starts in (("P", 12, seeds), ("C", 24, PERIOD_24)):
        for i, seed in enumerate(starts, 1):
            rows = orbit(seed, period)
            sources[f"{key}{i:02}"] = orbit(min(rows), period)
    assert len(sources) == 42 and len(set(sum(sources.values(), ()))) == 14*12 + 28*24
    assert sources["P05"][0] == PARENT
    return sources


def alignments(sources):
    """Compare the longest shared high part with the longest common interface."""
    parent = sources["P05"]
    matches = Counter()
    differences = Counter()
    for name, rows in sources.items():
        if not name.startswith("C"):
            continue
        offset = rows[0].bit_length() - PARENT.bit_length()
        # These particular minima give the matching phases. Verify every tick.
        d = max((x ^ (y >> offset)).bit_length() for x, y in zip(parent*2, rows))
        for cut in (d, d+1):
            top, tr = interface(parent, cut)
            high, child = interface(rows, offset+cut)
            assert high == 2*top
            diff = [t for t, (a, b) in enumerate(zip(tr*2, child)) if a != b]
            if cut == d:
                t, = diff
                assert (tr[t % 12], child[t], high[t] & 1) == ((0, 0), (2, 1), 0)
                differences[d, t] += 1
                assert child[:12] != child[12:]
                check_strip(rows, offset+cut, child)
            else:
                assert not diff
                check_strip(rows, offset+cut, tr)
                matches[d, cut, "".join("ABC"[s] for s, _ in tr)] += 1
    print("1494: shared rows cut, shared state cut, repeated states, number of children")
    for entry, count in sorted(matches.items()):
        print(*entry, count)
    assert sorted(matches.values()) == [1, 27]
    print("Single A/0 to C/1 difference by (cut, phase)", dict(differences))
    assert differences == {(8, 3): 27, (19, 13): 1}


def literal(trace, h):
    """Independent small-height check. Enumerate all blocks and all starts."""
    edges = []
    for target, bit in trace:
        layer = []
        for v in range(1 << h):
            for q in range(3):
                state, bits = segment(q, v, h)
                if state == target:
                    layer.append((v, (bits | (bit << h)) >> 1, q, bits & 1))
        edges.append(layer)
    return prune(edges)


def exact_rows(high, trace, h, blocks):
    rows = tuple((high[t % len(high)] << h) + v for t, v in enumerate(blocks))
    assert all(scan(0, x) >> 1 == y for x, y in zip(rows, rows[1:] + rows[:1]))
    assert interface(rows, h)[1] == trace * (len(rows) // len(trace))
    period = (rows + rows).index(rows[0], 1)
    assert len(rows) % period == 0 and orbit(rows[0], period) * (len(rows)//period) == rows
    return min(rows), period


def classify(rows, d, check):
    high, trace = interface(rows, d)
    last, matches, starts = 0, set(), []
    for h, edges in strips(trace):
        last = h
        if check and h <= 6:
            ref = literal(trace, h)
            assert list(map(set, ref)) == list(map(set, edges))
        if h >= d:
            for blocks in closed_blocks(edges):
                target, period = exact_rows(high, trace, h, blocks)
                matches.add((h, target, period))
                if h > d:
                    for v in blocks[::len(trace)]:
                        starts.append((h, v, len(blocks)))
    if check and last < 6:
        assert not literal(trace, last+1)
    if d:
        assert (d, rows[0], len(rows)) in matches
    return last, sorted(match for match in matches if match[0] > d), starts


def census(sources, check, expected):
    by_seed = {rows[0]: name for name, rows in sources.items()}
    for name, rows in sources.items():
        for d in range(LIMIT):
            last, matches, starts = classify(rows, d, check)
            expected.extend(f"{name} {d} {h} {v} {ticks}" for h, v, ticks in starts)
            links = []
            for h, target, period in matches:
                dest = by_seed.get(target, f"{target:#x}")
                links.append((h, dest, period))
            yield name, d, last, links


def audit(executable, sources, expected):
    """Independently check *every* phase-zero solution at each h > d."""
    queries = [" ".join([name, str(len(rows)), *(str(x % (1 << LIMIT)) for x in rows)])
               for name, rows in sources.items()]
    lines = subprocess.run([executable.resolve()], input="\n".join(queries)+"\n",
                           capture_output=True, text=True, check=True).stdout.splitlines()
    count = len(sources) * sum(h * 2**h for h in range(1, LIMIT+1))
    assert lines.pop() == f"checked {count}"
    assert sorted(lines) == sorted(expected)
    print(f"Direct replay agrees on {len(lines)} phase-zero hits among {count:,} blocks.")


def main():
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare all literal strips through height 6")
    parser.add_argument("--audit", type=Path, help="path to the compiled SmallMachine1494PeriodicReplay")
    parser.add_argument("--csv", type=Path, help="write one line per cycle with the results by cut")
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable Python assertions")
    sources = inputs()
    controls_11286()
    alignments(sources)
    expected = []
    data = list(census(sources, args.check, expected))
    if args.audit:
        audit(args.audit, sources, expected)
    for key in "PC":
        part = [r for r in data if r[0][0] == key]
        passes = [(a, d) for a, d, last, _ in part if last == LIMIT]
        hits = [(a, d, h, b, p) for a, d, _, links in part for h, b, p in links]
        print(key, "cuts", len(part), "alive at 20", len(passes), "sources", len({a for a, _ in passes}))
        print("exact longer:", len(hits), "cuts", len({(a, d) for a, d, *_ in hits}),
              "sources", len({a for a, *_ in hits}), "periods", sorted(Counter(v[-1] for v in hits).items()))
        pairs = {}
        for a, d, h, b, p in hits:
            pairs.setdefault((a,b), (d,h))
        print("distinct pairs", len(pairs), "at first matching cut", pairs)
        print("height 20 passes by d", [sum(b == d for _, b in passes) for d in range(LIMIT)])
        assert all(period == len(sources[a]) and b in sources for a, _, _, b, period in hits)
        assert (len(passes), len(hits), len(pairs)) == ((174, 78, 8) if key == "P" else (344, 54, 10))
    if args.csv:
        import csv
        with args.csv.open("w", newline="") as f:
            writer = csv.writer(f, lineterminator="\n")
            writer.writerow(["id", "minimum_hex", "width", *(f"d{i}" for i in range(LIMIT)),
                             "longer matches (source cut/target cut/target)"])
            for name, rows in sources.items():
                part = [(d, last, links) for a, d, last, links in data if a == name]
                writer.writerow([name, hex(rows[0]), rows[0].bit_length(),
                                 *(last for _, last, _ in part),
                                 " ".join(f"{d}/{h}/{b}" for d, _, links in part for h, b, _ in links)])


if __name__ == "__main__":
    main()
