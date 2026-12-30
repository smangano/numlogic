"""Bit-parallel implementation of D2.9's bounded clique and coloring search."""
from . import d29


def _columns(mask):
    # Avoid one very wide subtraction per set bit on long suffix rows.
    if mask.bit_length() < 256:
        yield from d29.members(mask)
    else:
        for chunk, byte in enumerate(mask.to_bytes((mask.bit_length()+7)//8, "little")):
            for bit in d29.members(byte):
                yield 8*chunk + bit


def _graph(cells):
    """Invert labeled cells to find all conflicting rows at once."""
    by_label = [{}, {}, {}]
    for i, row in enumerate(cells):
        bit = 1 << i
        for label, cols in enumerate(row):
            groups = by_label[label]
            for h in cols:
                groups[h] = groups.get(h, 0) | bit
    adj = []
    for row in cells:
        neighbors = 0
        for label, cols in enumerate(row):
            a, b = by_label[(label+1) % 3], by_label[(label+2) % 3]
            for h in cols:
                neighbors |= a.get(h, 0) | b.get(h, 0)
        adj.append(neighbors)
    return adj


def _color(pool, steps):
    """Take each first-fit class in turn, highest priority at the high bit.

    The first class takes exactly the vertices compatible with its earlier
    members. Deleting that class leaves the same problem for the next one.
    """
    parts = []
    while pool:
        before = available = pool
        while available:
            bit, later = steps[available.bit_length()-1]
            pool ^= bit
            available &= later
        parts.append(before ^ pool)
    return parts


def _saturation(adj):
    """Parallel binary counters hold saturation degrees in priority order."""
    pool = (1 << len(adj))-1
    counts, blocked, colors = [], [], []
    while pool:
        # Compare the highest differing counter bit first; tie by priority.
        candidates = pool
        for plane in reversed(counts):
            candidates = candidates & plane or candidates
        i = candidates.bit_length()-1
        bit = 1 << i
        pool ^= bit
        for j, mask in enumerate(blocked):
            if not mask & bit:
                break
        else:
            j = len(colors)
            colors.append(0)
            blocked.append(0)
        colors[j] |= bit
        carry = pool & adj[i] & ~blocked[j]
        blocked[j] |= adj[i]
        for k, plane in enumerate(counts):
            counts[k] ^= carry
            carry &= plane
            if not carry:
                break
        if carry:
            counts.append(carry)
    return colors


def bounds(rows, initial=()):
    """Return the same witnesses, tie breaks and branch count as d29.bounds."""
    cells = [tuple(tuple(_columns(mask)) for mask in row) for row in rows]
    adj = _graph(cells)
    n = len(adj)
    vertices = list(rows.values())
    # In ranked masks the highest bit wins on degree, then lowest original ID.
    order = sorted(reversed(range(n)), key=lambda i: adj[i].bit_count())
    ranked = _graph([cells[i] for i in order])
    universe = (1 << n)-1
    # Each selection leaves only lower-priority non-neighbors eligible.
    steps = [(1 << i, ((1 << i) - 1) & ~mask) for i, mask in enumerate(ranked)]
    parts = min((_saturation(ranked), _color(universe, steps)), key=len)
    colors = [sum(1 << order[i] for i in d29.members(part)) for part in parts]
    colors = min((colors, d29._color(adj, range(n))), key=len)
    best = list(initial)
    if len(set(best)) != len(best) or not all(
            0 <= v < n and all(adj[v] >> u & 1 for u in best if u != v) for v in best):
        raise RuntimeError("invalid initial clique")
    choices = universe
    greedy = []
    while choices:
        i = max(d29.members(choices), key=lambda v: (adj[v] & choices).bit_count())
        greedy.append(i)
        choices &= adj[i]
    if len(greedy) > len(best):
        best = greedy
    visits = 0

    def expand(stack, pool):
        nonlocal best, visits
        if len(best) == len(colors) or visits >= d29.BRANCHES:
            return
        visits += 1
        parts = _color(pool, steps)
        for j in reversed(range(len(parts))):
            if len(stack)+j+1 <= len(best):
                return
            # Within each class D2.9 branches in original vertex order.
            for i in sorted(d29.members(parts[j]), key=order.__getitem__):
                if visits >= d29.BRANCHES or len(best) == len(colors):
                    return
                nxt = stack + [order[i]]
                if len(nxt) > len(best):
                    best = nxt
                pool ^= 1 << i
                rest = pool & ranked[i]
                if len(nxt) + rest.bit_count() > len(best):
                    expand(nxt, rest)

    expand([], universe)
    if any(part & adj[i] for part in colors for i in d29.members(part)):
        raise RuntimeError("invalid coloring")
    proof = dict(prefixes=[list(vertices[i]) for i in sorted(best)], upper=len(colors),
                 profiles=n, edges=sum(m.bit_count() for m in adj)//2, branches=visits)
    return proof, colors
