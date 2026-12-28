"""Maximum incompatible cuts on the same 109 label words at five depths.

Generate lower witnesses and matching color covers. Check the covers on
every original cut, including the two ends. Run with --check to bypass
the search. No dependencies beyond Python 3.10 and this directory.

See notes/1494-symbolic-cuts.md and Gruber & Holzer (2006), Theorem 8.
"""

import argparse
import json
from functools import cache
from itertools import combinations
from pathlib import Path
import re

from free_bit import scan
from replay_lifts import chain, labels, trace
from symbolic_lifts import image

RESULT = Path(__file__).resolve().parents[2] / "results/rigidity1494/symbolic-cuts.json"
DEPTHS = range(2, 7)
LAST = 108
CONTROL = (("233232", "102"), ("23323", "2102"), ("210", "20230"), ("123", "323"))


def sample():
    words = [labels(p) for p in chain(trace())]
    assert len(words) == 115 and LAST + max(DEPTHS) == len(words) - 1
    return words[:LAST + 1]


def signatures(words, table, dead):
    """A left state and the set of states from which the suffix succeeds."""
    final = ((1 << len(table)) - 1) ^ (1 << dead)
    for level, word in enumerate(words):
        states = [0]
        for a in word:
            states.append(table[states[-1]][int(a)])
        assert states[-1] != dead, ("original fails", level)
        mask = final
        for i in range(len(word), -1, -1):
            assert mask >> states[i] & 1
            yield (level, i), (states[i], mask)
            if i:
                a = int(word[i-1])
                mask = sum(1 << q for q, row in enumerate(table) if mask >> row[a] & 1)


def conflict(left, right):
    p, s = left
    q, t = right
    return not ((t >> p) & (s >> q) & 1)


def graph(cuts):
    # With the same prefix state, a smaller mask preserves every conflict.
    # Only the search uses this reduction. Verification uses the original cuts.
    types = list(dict.fromkeys(cuts.values()))
    keep = [(p, s) for p, s in types
            if not any(q == p and t != s and t & s == t for q, t in types)]
    degree = {a: sum(conflict(a, b) for b in keep) for a in keep}
    keep.sort(key=lambda a: -degree[a])
    return keep, [{j for j, b in enumerate(keep) if conflict(a, b)} for a in keep]


def color(edges):
    """Greedy saturation coloring. A witness of matching size proves optimality."""
    assigned = {}
    palette = [set() for _ in edges]
    remaining = set(range(len(edges)))
    while remaining:
        i = max(remaining, key=lambda j: (len(palette[j]), len(edges[j]), -j))
        c = next(j for j in range(len(edges)) if j not in palette[i])
        assigned[i] = c
        remaining.remove(i)
        for j in edges[i]:
            palette[j].add(c)
    return assigned


def rainbow(edges, colors):
    """Look for one vertex from each color, all in mutual conflict."""
    groups = [set() for _ in range(1 + max(colors.values()))]
    for i, c in colors.items():
        groups[c].add(i)

    def visit(todo):
        if not todo:
            return []
        head = min(range(len(todo)), key=lambda i: len(todo[i]))
        for i in sorted(todo[head]):
            path = visit([pool & edges[i] for j, pool in enumerate(todo) if j != head])
            if path is not None:
                return [i] + path
        return None

    witness = visit(groups)
    if witness is None:
        raise ValueError("No matching clique for this coloring. Maximum undecided.")
    return witness


def generate(cuts):
    keep, edges = graph(cuts)
    colors = color(edges)
    witness = rainbow(edges, colors)
    example = {}
    for location, key in cuts.items():
        example.setdefault(key, location)
    # For a color, store the left states of all representatives in it.
    # Every member's suffix must allow all these states.
    cover = [0] * len(witness)
    for i, c in colors.items():
        cover[c] |= 1 << keep[i][0]
    return {
        "types": len(set(cuts.values())),
        "witness": sorted([list(example[keep[i]]) for i in witness]),
        "colors": [hex(n) for n in cover],
    }


def raw_filter(k):
    """Independent check using the arithmetic scanner and 2^k low rows.

    The parent parity plus k extra bits determine the projected branch and
    the next low k bits. Both boundary sets start full. Work in both
    directions without minimizing states or reading the search tables.
    """
    n = 1 << k
    # Store only the actual arcs. With 65,536 low rows, storing each
    # destination as an entire integer mask would take gigabytes.
    forward = [[[] for _ in range(n)] for _ in range(4)]
    backward = [[[] for _ in range(n)] for _ in range(4)]
    for p in range(2):
        for low in range(n):
            for b in range(2):
                y = scan(b, p * n + low) // 2
                high, dest = divmod(y, n)
                branch, = [c for c in range(2) if scan(c, p) // 2 == high]
                tag = 2 * p + branch
                forward[tag][low].append(dest)
                backward[tag][dest].append(low)

    # Iterate over set bits byte by byte. This keeps the interface as
    # integer masks and avoids a full-width shift or XOR for every arc.
    byte_count = (n + 7) // 8
    bits = [[j for j in range(8) if (i >> j) & 1] for i in range(256)]
    nonzero = re.compile(rb"[^\x00]")

    @cache
    def step(reverse, mask, a):
        row = (backward if reverse else forward)[int(a)]
        out = bytearray(byte_count)
        data = mask.to_bytes(byte_count, "little")
        for match in nonzero.finditer(data):
            i = match.start()
            for j in bits[data[i]]:
                for d in row[i * 8 + j]:
                    out[d // 8] |= 1 << (d % 8)
        return int.from_bytes(out, "little")

    def run(word, reverse=False):
        seq = [(1 << n) - 1]
        for a in reversed(word) if reverse else word:
            seq.append(step(reverse, seq[-1], a))
        return seq[::-1] if reverse else seq

    return run


def verify(k, words, cuts, result):
    """Check both bounds afresh. No use of graph, color or clique search."""
    run = raw_filter(k)
    if k == 4:
        assert all(any(u + v in w for w in words) and run(u + v)[-1] for u, v in CONTROL)
        for (u, v), (x, y) in combinations(CONTROL, 2):
            assert not (run(u + y)[-1] and run(x + v)[-1])
    assert result["types"] == len(set(cuts.values()))
    witness = []
    for level, i in result["witness"]:
        assert (level, i) in cuts
        word = words[level]
        witness.append((word[:i], word[i:]))
    for (u, v), (x, y) in combinations(witness, 2):
        assert not (run(u + y)[-1] and run(x + v)[-1])

    classes = [int(h, 16) for h in result["colors"]]
    assert len(classes) == len(witness)
    # A class C covers (p,S) iff p belongs to C and C is a subset of S.
    # Use this assignment only as a hint, then check all crossings again
    # using the raw, independently generated transition relation.
    groups = [(set(), set()) for _ in classes]
    checked = 0
    for level, w in enumerate(words):
        fwd, rev = run(w), run(w, True)
        for i, (left, right) in enumerate(zip(fwd, rev, strict=True)):
            assert left & right, ("raw filter rejects", level, i)
            p, mask = cuts[level, i]
            c = next((j for j, C in enumerate(classes) if C >> p & 1 and C & mask == C), None)
            assert c is not None, ("uncovered cut", k, level, i)
            groups[c][0].add(left)
            groups[c][1].add(right)
            checked += 1
    assert checked == len(cuts) == sum(len(w) + 1 for w in words)
    for lefts, rights in groups:
        assert lefts and rights and all(f & r for f in lefts for r in rights)


def main():
    if not __debug__:
        raise SystemExit("Run without -O. The verifier uses assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="verify saved bounds without searching")
    mode.add_argument("--write", action="store_true", help="regenerate the saved witnesses")
    args = parser.parse_args()
    saved = json.loads(RESULT.read_text()) if args.check else {}
    words = sample()
    print(f"Levels 0..{LAST}, {len(words)} words, {sum(len(w)+1 for w in words)} cuts")
    print("Depth  DFA states  Cut types  Clique  Colors")
    for k in DEPTHS:
        table, dead = image(k)
        cuts = dict(signatures(words, table, dead))
        if not args.check:
            saved[str(k)] = generate(cuts)
        data = saved[str(k)]
        verify(k, words, cuts, data)
        print(f"{k:5}  {len(table):10}  {data['types']:9}  "
              f"{len(data['witness']):6}  {len(data['colors']):6}")
    if not args.check:
        text = json.dumps(saved, indent=2) + "\n"
        if args.write:
            RESULT.write_text(text)
        else:
            assert text == RESULT.read_text(), "Regenerated witnesses differ from the saved ones."


if __name__ == "__main__":
    main()
