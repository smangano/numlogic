"""Check the cost of extending low messages one high bit at a time.

Two lows at width n must be separated if the same bits can be appended
to both, up to any tested width j, to make a conflict at that width.
Allow the updater to know n for free. All graphs are finite.
"""

from machine import Cut, normalize
import conflicts


def direct(n, cap):
    rows = conflicts.reach(n)
    groups = conflicts.group_lows(n, cap, rows, sorted({x >> n for x in rows}))
    adj, _, _ = conflicts.graph(groups)
    masks = [sum(1 << l for l in block) for block in groups.values()]
    edges = [0]*(1 << n)
    for lows, neighbors in zip(groups.values(), adj):
        banned = sum(masks[j] for j in neighbors)
        for l in lows:
            edges[l] = banned
    return edges


def lift(edges, later):
    if later is None:
        return edges
    size = len(edges)
    assert len(later) == 2*size
    mask = (1 << size)-1
    return [a | (later[i] & mask) | (later[size+i] >> size)
            for i,a in enumerate(edges)]


def indices(bits):
    while bits:
        lsb = bits & -bits
        yield lsb.bit_length()-1
        bits -= lsb


def greedy(edges):
    # Only claim the witnessed lower bound. Vertices with identical
    # neighborhoods are interchangeable for clique search.
    rep = {}
    for i, row in enumerate(edges):
        rep.setdefault(row,i)
    remain = sum(1 << i for i in rep.values())
    best = []
    for first in [None] + sorted(rep.values(), key=lambda i: -edges[i].bit_count())[:20]:
        choices = remain
        clique = []
        if first is not None:
            choices &= edges[first]
            clique.append(first)
        while choices and choices.bit_count()+len(clique)>len(best):
            v = max(indices(choices), key=lambda i: (edges[i] & choices).bit_count())
            clique.append(v)
            choices &= edges[v]
        if len(clique)>len(best):
            best=clique
    return sorted(best)


def refine(now, after):
    if after is None:
        return now
    d = len(now)
    assert len(after)==2*d
    return normalize(zip(now,after[:d],after[d:]))


def failure(now, after):
    """First equal pair with unequal children, if any."""
    d = len(now)
    for b in range(2):
        first = {}
        for x, m in enumerate(now):
            y = first.setdefault(m, x)
            if after[y+d*b] != after[x+d*b]:
                return dict(left=y, right=x, appended=b)
    return None
