"""Exhaustive permanent-A extensions of the three specified table 11286 cycles.

Run python3 -B experiments/SmallMachine11286Boundary.py (no packages).
Add --direct for a second exhaustive pass using whole integer orbits.
Claude's extend.py uses (phase, block) pairs. Here we instead compose one
full period, then find *all* cycles of that partial return map, including
period multipliers. No orbit cutoff. Bit zero is read first.
"""
from argparse import ArgumentParser
from array import array
from collections import Counter


def table(code):
    return [divmod(code // 6**i % 6, 2) for i in range(6)]


def scan(rules, x, width):
    q = y = 0
    for i in range(width):
        q, b = rules[2*q + ((x >> i) & 1)]
        y |= b << i
    return q, y


def raw(rules, x):
    # Verify silent continuation on this input rather than truncating it.
    q, y = scan(rules, x, x.bit_length() + 3)
    seen = set()
    while q not in seen:
        seen.add(q)
        q, b = rules[2*q]
        assert b == 0
    return y


def cycle(rules, x, p):
    seq = []
    for _ in range(p):
        seq.append(x)
        x = raw(rules, x) >> 1
    assert x == min(seq) == seq[0] and len(set(seq)) == p
    return tuple(seq)


def driver(rules, high):
    return tuple(raw(rules, x) & 1 for x in high)


def columns(rules, limit):
    # Append a most significant bit to every existing lower block. Retain
    # just the output of blocks ending in A, with -1 for all other blocks.
    q, out = bytearray(1), array("i", [0])
    for j in range(1, limit+1):
        n = 1 << (j-1)
        q2, out2 = bytearray(2*n), array("i", [0]) * (2*n)
        valid = array("i", [-1]) * (2*n)
        for b in (0, 1):
            for x in range(n):
                s, bit = rules[2*q[x] + b]
                i = x + b*n
                q2[i] = s
                out2[i] = out[x] + bit*n
                if s == 0:
                    valid[i] = out2[i] >> 1
        q, out = q2, out2
        yield j, valid


def rings(edges):
    """All cycles of a partial map; each vertex has at most one successor."""
    marks = bytearray(len(edges))
    for start in range(len(edges)):
        if marks[start] or edges[start] < 0:
            continue
        v = start
        while v >= 0 and not marks[v]:
            marks[v] = 1
            v = edges[v]
        if v >= 0 and marks[v] == 1:
            ring = [v]
            w = edges[v]
            while w != v:
                ring.append(w)
                w = edges[w]
            yield ring
        v = start
        while v >= 0 and marks[v] == 1:
            marks[v] = 2
            v = edges[v]


def extensions(rules, high, j, valid):
    inject = tuple(b << (j-1) for b in driver(rules, high))
    edges = array("i", [-1]) * (1 << j)
    for x, first in enumerate(valid):
        if first < 0:
            continue
        v = x
        for top in inject:
            v = valid[v]
            if v < 0:
                break
            v += top
        edges[x] = v
    for ring in rings(edges):
        # Each extension meets phase zero; its period is p * len(ring).
        seq = []
        for v in ring:
            for h, top in zip(high, inject):
                seq.append((h << j) | v)
                assert valid[v] >= 0
                v = valid[v] + top
        # Replay the full integer ticks and the boundary independently.
        i = seq.index(min(seq))
        found = cycle(rules, seq[i], len(seq))
        assert found == tuple(seq[i:] + seq[:i])
        assert all(scan(rules, x, j)[0] == 0 for x in found)
        yield found


def direct(rules, high, j):
    """Small-width cross-check using whole integers, without the return map."""
    found = set()
    for v in range(1 << j):
        x = (high[0] << j) + v
        seen = set()
        while x not in seen and scan(rules, x, j)[0] == 0:
            seen.add(x)
            x = raw(rules, x) >> 1
        if seen and x == (high[0] << j) + v:
            found.add((min(seen), len(seen)))
    return found


def experiment(code, seeds, limit, check_all=False):
    rules = table(code)
    inputs = [cycle(rules, x, p) for x, p in seeds]
    hits = []
    for j, valid in columns(rules, limit):
        for high in inputs:
            lifted = list(extensions(rules, high, j, valid))
            ids = {(c[0], len(c)) for c in lifted}
            assert len(ids) == len(lifted)
            if check_all or j <= 8:
                assert ids == direct(rules, high, j)
            for c in lifted:
                hits.append((high[0], j, c[0], len(c)))
                bits = "".join(map(str, driver(rules, c)))
                print(f"{code} high={high[0]} j={j} min={c[0]} p={len(c)} driver={bits}")
    print(f"{code}: {len(inputs)} high cycles, j=1..{limit}, "
          f"{len(inputs)*((2 << limit)-2):,} phase-zero blocks, {len(hits)} lifts")
    return hits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--direct", action="store_true", help="repeat every width on full inputs")
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable Python assertions to run this experiment")
    assert list(rings([1, 0, -1, 1, 5, 6, 5])) == [[0, 1], [5, 6]]
    for code, expected in ((315, [9]), (321, [10, 11])):
        lifts = experiment(code, [(2, 2)], 2)
        assert sorted(lifts) == [(2, 2, x, 2) for x in expected]
    lifts = experiment(11286, [(138, 8), (35545, 8), (2274912, 8)], 20, args.direct)
    print("periods", dict(Counter(p for _, _, _, p in lifts)))
    assert sorted(lifts) == [
        (138, 8, 35545, 8),
        (138, 14, 2274912, 8),
        (138, 20, 145594370, 8),
        (138, 20, 145594580, 16),
    ]
    if args.direct:
        print("Direct whole-integer replay agrees at all widths.")
