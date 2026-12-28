"""Verify the uniform two-fifths bound for 11286, using only Python 3.10+.

A mask has 1 for a required quiet observation, 0 for a wildcard, in
chronological order. The verifier does not trust the choice of masks.
The two finite graphs below read different things: one reads bits of a
single integer, the other reads successive quiet/active observations.
"""
from pathlib import Path

from SmallMachine11286PowerCycles import scan, decode, escaping_block

MASKS = Path(__file__).resolve().parents[1] / 'results/11286/quiet-masks.txt'
BOUND = 40


def tick(x):
    return scan(x) >> 1


def before(x):
    bit = x.bit_count() % 2
    prev = decode(2*x + bit, 0)
    assert tick(prev) == x
    return prev


def weight(x):
    return -3 if escaping_block(x) else 2


def advance(stack, bit, mask):
    # 0,1,2 are A,B,C. On a required quiet layer remember the bit
    # read at C for one more step (3=110, 4=111, low bit first).
    out = []
    for i, mode in enumerate(stack):
        if mode >= 3 and bit:
            return None
        q = (0, 1, 2, 1, 0)[mode]
        row = 11286 // 6**(2*q + bit) % 6
        out.append(3 + bit if q == 2 and mask[i] == '1' else row // 2)
        bit = row % 2
    # The newest layer just discarded its first output.
    if len(stack) < len(mask):
        out.append(0)
    return tuple(out)


def preimages(mask):
    """Enumerate ALL integers realizing the mask, proving the list finite."""
    start = (0,)
    nodes = [start]
    seen = {start}
    edges, back = {}, {}
    for q in nodes:
        edges[q] = tuple(advance(q, b, mask) for b in (0, 1))
        for v in edges[q]:
            if v is None:
                continue
            back.setdefault(v, []).append(q)
            if v not in seen:
                seen.add(v)
                nodes.append(v)
    # Zero padding flushes every surviving layer to A. If a finite
    # word works, it has a zero-padded representative ending at sink.
    sink = (0,) * len(mask)
    assert edges[sink][0] == sink
    todo = [sink]
    live = {sink}
    for v in todo:
        for q in back.get(v, []):
            if q not in live:
                live.add(q)
                todo.append(q)
    assert edges[sink][1] not in live
    layer = [(start, 0)]
    for i in range(len(live)+1):
        if all(q == sink for q, x in layer):
            # No later 1 can now be read. Check every result again on F.
            answers = {x for q, x in layer}
            for x in answers:
                for m in mask:
                    assert m == '0' or not escaping_block(x)
                    x = tick(x)
            return answers, len(nodes)
        layer = [(v, x + (b << i)) for q, x in layer
                 for b, v in enumerate(edges[q]) if v in live]
    raise AssertionError(f"Unresolved mask {mask}")


def avoiding_score(masks, expected=14):
    """Each state remembers the set of proper mask prefixes just matched."""
    prefixes = [frozenset()]
    ids = {prefixes[0]: 0}
    edges = []
    starts = frozenset(masks)
    for active in prefixes:
        row = []
        # Store unmatched tails of all masks that can still finish.
        for quiet in (False, True):
            tails = frozenset(w[1:] for w in active | starts if quiet or w[0] == '0')
            if '' in tails:
                continue  # A complete match makes this transition forbidden.
            if tails not in ids:
                ids[tails] = len(ids)
                prefixes.append(tails)
            row.append((ids[tails], 2 if quiet else -3))
        edges.append(row)
    # Compute a potential, then check it independently on every edge.
    n = len(edges)
    h = [0] * n
    for _ in range(n):
        changed = False
        for q, row in enumerate(edges):
            for v, charge in row:
                if h[v] < h[q] + charge:
                    h[v] = h[q] + charge
                    changed = True
        if not changed:
            break
    assert all(h[v] >= h[q]+d for q, row in enumerate(edges) for v,d in row)
    assert max(h)-h[0] == expected, max(h)-h[0]
    return n, max(h)-h[0]


def exceptions():
    # Minimal representatives of all six exceptional cycles.
    out = set()
    for x, period, active in ((0,1,0), (1,1,0), (2,13,1), (8,4,1),
                              (21,4,1), (23,9,2)):
        z = x
        count = 0
        for _ in range(period):
            assert z not in out and z >= x
            out.add(z)
            count += int(escaping_block(z))
            z = tick(z)
        assert z == x and count == active and 5*count < 2*period
    return out


def side(x, backward):
    """Start at the cut just before x. Track the peak until debt is paid."""
    score = peak = 0
    for n in range(1, 201):
        if backward:
            x = before(x)
        score += weight(x)
        peak = max(score, peak)
        if not backward:
            x = tick(x)
        if score <= -BOUND:
            return peak, n
    raise AssertionError(f'No verified repayment, direction {backward}')


def main():
    masks = MASKS.read_text().split()
    assert len(masks) == len(set(masks)) == 154
    assert all(w[0] == w[-1] == '1' and set(w) <= {'0','1'} for w in masks)
    print("avoidance states, maximum excess", avoiding_score(masks))
    small = exceptions()
    marked = set()
    total = 0
    for w in masks:
        seeds, states = preimages(w)
        marked.update(seeds)
        total += states
    print("masks, total bit-reader states, distinct seeds, maximum",
          len(masks), total, len(marked), max(marked))
    assert len(marked) == 943
    peaks = []
    for x in marked - small:
        f, n = side(x, False)
        b, m = side(x, True)
        assert f+b <= BOUND, (x, f, b)
        peaks.append((f+b, n, m))
    assert len(peaks) == 916 and [max(col) for col in zip(*peaks)] == [40, 120, 102]
    print("nonexceptional seeds, peak, longest forward and backward checks",
          len(peaks), *(max(col) for col in zip(*peaks)))
    x = 449
    assert x not in small
    z = x
    active = 0
    for _ in range(60):
        active += int(escaping_block(z))
        z = tick(z)
    assert 2*60 - 5*active == BOUND
    print("sharpness witness", x, "active observations in 60 ticks", active)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O so all checks are enabled.")
    main()
