"""Bounded multiplicity on the specified rows forces a bounded language.

Read notes/11286-escape.md for the reduction. Each reduced graph has two
columns per vertex, indexed by the emitted bit. -1 means a missing edge.
Only closed walks have to survive the graph reductions.
"""
from functools import lru_cache
from itertools import product

from SmallMachine11286Frequency import MASKS, avoiding_score
from SmallMachine11286PowerCycles import TABLE, escaping_block


def multiplicity(x):
    """Count C at position i followed by a 1 at position i+1."""
    count = q = 0
    while x:
        count += int(q == 2 and (x >> 1) & 1)
        q = TABLE[2*q + (x & 1)][0]
        x >>= 1
    return count


def cyclic_edges(graph):
    """Keep precisely the edges internal to strongly connected components."""
    # Kosaraju's two passes. ~u is the return marker after visiting u.
    seen = set()
    order = []
    for root in range(len(graph)):
        if root in seen:
            continue
        todo = [root]
        while todo:
            u = todo.pop()
            if u < 0:
                order.append(~u)
            elif u not in seen:
                seen.add(u)
                todo.append(~u)
                todo.extend(v for v in graph[u] if v >= 0)
    incoming = [[] for _ in graph]
    for u, row in enumerate(graph):
        for v in row:
            if v >= 0:
                incoming[v].append(u)
    component = {}
    for root in reversed(order):
        if root in component:
            continue
        component[root] = root
        todo = [root]
        for u in todo:
            for v in incoming[u]:
                if v not in component:
                    component[v] = root
                    todo.append(v)
    assert len(component) == len(graph)
    keep = [u for u, row in enumerate(graph)
            if any(v >= 0 and component[u] == component[v] for v in row)]
    ids = {u: i for i, u in enumerate(keep)}
    return [tuple(ids[v] if v >= 0 and component[u] == component[v] else -1
                  for v in graph[u]) for u in keep]


def quotient(graph):
    """Merge equal future languages. Check that all labeled edges survive."""
    labels = [0] * len(graph)
    while True:
        index = {}
        new = []
        for row in graph:
            dest = tuple(labels[v] if v >= 0 else -1 for v in row)
            new.append(index.setdefault(dest, len(index)))
        if new == labels:
            result = list(index)
            for u, row in enumerate(graph):
                for b, v in enumerate(row):
                    if v >= 0:
                        assert result[labels[u]][b] == labels[v]
            return result
        labels = new


@lru_cache(maxsize=512)
def core(mask):
    if not mask:
        return [(0, 0)]  # identity before the first layer
    prev = core(mask[:-1])
    monitored = mask[-1] == '1'
    modes = (0, 1, 2, 1, 0) if monitored else (0, 1, 2)
    graph = []
    for row in prev:
        for mode, q in enumerate(modes):
            out = [-1, -1]
            for bit, v in enumerate(row):
                if v < 0 or (mode >= 3 and bit):
                    continue  # absent edge or detected event
                r, emitted = TABLE[2*q + bit]
                if monitored and q == 2:
                    r = 3 + bit
                assert out[emitted] == -1
                out[emitted] = len(modes)*v + r
            graph.append(tuple(out))
    return quotient(cyclic_edges(graph))


def five_cycles():
    """For the cutoff theorem, also check the uncompressed 5-layer graph."""
    states = list(product(range(5), repeat=5))
    ids = {s: i for i, s in enumerate(states)}
    graph = []
    for s in states:
        row = []
        for bit in (0, 1):
            after = []
            for mode in s:
                if mode >= 3 and bit:
                    break
                q = (0, 1, 2, 1, 0)[mode]
                r, emitted = TABLE[2*q+bit]
                after.append(3 + bit if q == 2 else r)
                bit = emitted
            row.append(ids.get(tuple(after), -1))
        graph.append(tuple(row))
    reduced = cyclic_edges(graph)
    assert all((a < 0) != (b < 0) for a, b in reduced)
    seen = set()
    cycles = []
    for i in range(len(reduced)):
        if i in seen:
            continue
        start = i
        word = ''
        while i not in seen:
            seen.add(i)
            a, b = reduced[i]
            word += str(int(a < 0))
            i = max(a, b)
        assert i == start
        cycles.append(word)
    assert cycles == ['0', '1000', '101110', '1100']
    print("cycles in the full five-layer graph", cycles)


def main():
    five_cycles()
    masks = (MASKS.parent / 'multiplicity-masks.txt').read_text().split()
    assert len(set(masks)) == len(masks) == 95
    assert all(w[0] == w[-1] == '1' and set(w) <= {'0', '1'} for w in masks)
    for x in range(1 << 16):
        assert (multiplicity(x) > 0) == escaping_block(x)
    for w in masks:
        assert all(a < 0 or b < 0 for a, b in core(w)), w
    print("masks, longest mask, largest final graph",
          len(masks), max(map(len, masks)), max(len(core(w)) for w in masks))
    print("avoidance states, maximum excess", avoiding_score(masks, expected=11))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O so all checks are enabled.")
    main()
