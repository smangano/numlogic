"""Finite output and continuation checks for scanner 14247, widths 12..16.

Run python3 -B experiments/SmallMachine14247Outputs.py from the repo root.
Use --csv for one seed per (width, output, high-one child), including the
minimum sample that preserves the current and next output sets.
"""
import argparse
from collections import Counter, defaultdict
import csv
from functools import lru_cache
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "claude" / "review" / "checks"))
from lists_14247 import extend, raw, F

WIDTHS = range(12, 17)
END = WIDTHS.stop


def bits(y):
    return f"{y:b}"[::-1] if y else ""


def dictionary():
    """Decode the five-column table in the note independently of the scanner."""
    note = (ROOT / "notes" / "14247-outputs.md").read_text()
    table = note.split("<!-- runs -->")[1].split("```text")[1].split("```")[0]
    outputs = {n: set() for n in WIDTHS}
    seen = set()
    for line in table.strip().splitlines():
        mask, *codes = line.split()
        assert len(mask) == len(WIDTHS) and set(mask) <= {"0", "1"} and "1" in mask
        for code in codes:
            w = "" if code == "e" else "0".join("1" * int(d) for d in code)
            y = int(w[::-1] or "0", 2)
            assert bits(y) == w and y not in seen
            seen.add(y)
            for n, flag in zip(WIDTHS, mask):
                if flag == "1":
                    outputs[n].add(y)
    return outputs


def loose_cover(outputs):
    """First matching expression, greedy groups. A fit, not an exact grammar."""
    # Each bracketed block has a separate nonnegative repeat count.
    patterns = (
        "[1][0]10[1]", "[01]0[01][1]", "1[01]0[01][1]", "[1][0][01111]",
        "[1]0[1]0111[010111]", "[1][01]01111[01]", "0[1]0[1]0[1]",
        "10111[01]0[01][1]", "1101111[0][01][1]", "[1]01[0111]10[1]",
    )
    block = r"\[([01]+)\]"
    regex = {p: re.compile(re.sub(block, r"((?:\1)*)", p)) for p in patterns}
    groups = defaultdict(list)
    for y in outputs:
        for p in patterns:
            match = regex[p].fullmatch(bits(y))
            if match:
                groups[p].append(match.groups())
                break
        else:
            raise AssertionError(y)
    expanded = set()
    for p in patterns:
        # Replace each captured variable block by the strings observed there.
        template = re.sub(block, "{}", p)
        a, b, c = map(set, zip(*groups[p]))
        expanded.update(template.format(i, j, k) for i in a for j in b for k in c)
    canonical = {w for w in expanded if not w or w.endswith("1")}
    assert {bits(y) for y in outputs} <= canonical
    return [len(groups[p]) for p in patterns], len(canonical)


def cases(outputs):
    """All valid independent deletions of at most three disjoint intervals."""
    words = {bits(y) for y in outputs}

    def visit(w, pos, starts, left):
        members = {s + w[pos:] for s in starts}
        # Taking all later blocks at their maximum must itself be legal.
        if not members <= words:
            return
        yield members
        if left:
            for i in range(pos, len(w)):
                for j in range(i + 1, len(w) + 1):
                    prefixes = {s + w[pos:end] for s in starts for end in (i, j)}
                    yield from visit(w, j, prefixes, left - 1)

    for top in words:
        yield from visit(top, 0, {""}, 3)


def packing(outputs):
    """Greedy pairwise incompatible collection. No optimality claim."""
    compatible = {bits(y): set() for y in outputs}
    for group in cases(outputs):
        for w in group:
            compatible[w].update(group)
    remaining = set(compatible)
    witnesses = []
    while remaining:
        w = min(remaining, key=lambda w: (len(compatible[w] & remaining), len(w), w[::-1]))
        witnesses.append(int(w[::-1] or "0", 2))
        remaining -= compatible[w]
    selected = {bits(y) for y in witnesses}
    assert all(compatible[w] & selected == {w} for w in selected)
    return sorted(witnesses)


@lru_cache(None)
def tick(x):
    """Direct oracle using the six transitions, independently of the stack."""
    q = y = i = 0
    while x or q != 2:
        q, b = ((1, 1), (2, 0), (2, 1), (2, 1), (2, 0), (0, 1))[2*q + (x & 1)]
        y |= b << i
        x >>= 1
        i += 1
    return y >> 1


def run(x, n):
    for _ in range(n):
        x = tick(x)
    return x


def response(s, tail):
    for q in s:
        tail = raw(q, tail)
    return tail


def layers():
    """Seed-indexed lists. Verify both possible tails against all direct orbits."""
    states = [()]
    data = {}
    for n in range(1, END + 1):
        step = {(s, b): extend(s, b) for s in set(states) for b in (0, 1)}
        states = [step[s, b] for b in (0, 1) for s in states]
        if n < WIDTHS.start:
            continue
        values = {s: response(s, 0) for s in set(states)}
        for x, s in enumerate(states):
            assert run(x, n) == values[s]
        if n in WIDTHS:
            probes = {s: response(s, 1) for s in values}
            for x, s in enumerate(states):
                assert run(x + (1 << n), n) == probes[s]
        data[n] = states, values
    return data


def future_counts(data):
    """Two states share a label iff all outputs through width END agree."""
    labels = {}
    counts = {}
    for n in range(END, WIDTHS.start - 1, -1):
        classes = {}
        updated = {}
        for s, y in data[n][1].items():
            children = () if n == END else tuple(labels[extend(s, b)] for b in (0, 1))
            updated[s] = classes.setdefault((y, children), len(classes))
        labels = updated
        counts[n] = len(classes)
    return counts


# Sets of new outputs with too few possible parents for a smaller sample.
DEFICITS = {
    12: {43, 57, 478, 509, 954, 1866},
    13: {31, 41, 253, 6058, 7663},
    14: {81, 189, 241, 495},
    15: set(),
    16: {41, 165, 229, 451, 954, 1821, 7646, 14685},
}


def sample(n, pairs, outputs, following):
    """Cover every current and next output. Certify optimal size by counting."""
    zero = {F(y) for y in outputs}
    parents = defaultdict(set)
    for y, z in pairs:
        if z not in zero:
            parents[z].add(y)
    assert zero | set(parents) == following
    # A simple greedy selection happens to attain the lower bound in this range.
    chosen = set()
    count = Counter()
    for z in sorted(parents, key=lambda v: (len(parents[v]), v)):
        y = min(parents[z], key=lambda v: (count[v], v))
        chosen.add((y, z))
        count[y] += 1
    for y, z in sorted(pairs):
        if not count[y]:
            chosen.add((y, z))
            count[y] += 1
    deficient = DEFICITS[n]
    assert deficient <= set(parents)
    neighbours = {y for z in deficient for y in parents[z]}
    assert len(chosen) == len(outputs) + len(deficient) - len(neighbours)
    xs = [pairs[key] for key in chosen]
    assert {run(x, n) for x in xs} == outputs
    assert {run(x + (b << n), n+1) for x in xs for b in (0, 1)} == following
    return chosen, len(parents)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", action="store_true", help="print the transition witnesses")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run without -O to enable checks")
    data = layers()
    outputs = dictionary()
    future = future_counts(data)
    union = set.union(*outputs.values())
    cover, expanded = loose_cover(union)
    writer = csv.writer(sys.stdout)
    if args.csv:
        writer.writerow(("width", "seed", "output", "high_zero", "probe", "high_one", "tag", "keep"))
    else:
        print("union", len(union), "common", len(set.intersection(*outputs.values())))
        print("loose cover", cover, "independent expansion", expanded)
        print("n lists outputs pairs split max bits new next sample through17 packing")
    for n in WIDTHS:
        states, values = data[n]
        assert outputs[n] == set(values.values())
        following = set(data[n+1][1].values())
        children = defaultdict(set)
        pairs = {}
        for x, s in enumerate(states):
            y = values[s]
            z = data[n+1][1][extend(s, 1)]
            assert F(y) == data[n+1][1][extend(s, 0)]
            assert z == F(response(s, 1))
            children[y].add(z)
            pairs.setdefault((y, z), x)
        chosen, new = sample(n, pairs, outputs[n], following)
        sizes = list(map(len, children.values()))
        witnesses = packing(outputs[n])
        if args.csv:
            for (y, z), x in sorted(pairs.items()):
                writer.writerow((n, x, y, F(y), response(states[x], 1), z,
                                 sorted(children[y]).index(z), int((y, z) in chosen)))
        else:
            print(n, len(values), len(outputs[n]), len(pairs), sum(k > 1 for k in sizes),
                  max(sizes), (max(sizes)-1).bit_length(), new, len(following),
                  len(chosen), future[n], len(witnesses))
            if n == 16:
                print("incompatible", witnesses)
                print("children of 29 with high bit 1", sorted(children[29]))
    assert [(run(x, 16), run(x + 65536, 17)) for x in (32769, 33937)] == [(29, 117), (29, 15)]
    for x, last in ((2048, 58), (2136, 10)):
        assert (run(x, 12), run(x + 4096, 12)) == (30, 7)
        assert [run(x + (t << 12), 14) for t in range(4)] == [15, 0, 15, last]


if __name__ == "__main__":
    main()
