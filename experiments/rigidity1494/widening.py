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
    edges = [0] * (1 << n)
    for lows, neighbors in zip(groups.values(), adj):
        banned = sum(masks[j] for j in neighbors)
        for l in lows:
            edges[l] = banned
    return edges


def lift(edges, later):
    if later is None:
        return edges
    size = len(edges)
    assert len(later) == 2 * size
    mask = (1 << size) - 1
    return [a | (later[i] & mask) | (later[size + i] >> size) for i, a in enumerate(edges)]


def indices(bits):
    while bits:
        lsb = bits & -bits
        yield lsb.bit_length() - 1
        bits -= lsb


def greedy(edges):
    # Get an initial lower bound. Vertices with identical
    # neighborhoods are interchangeable for clique search.
    rep = {}
    for i, row in enumerate(edges):
        rep.setdefault(row, i)
    remain = sum(1 << i for i in rep.values())
    best = []
    for first in [None] + sorted(rep.values(), key=lambda i: -edges[i].bit_count())[:20]:
        choices = remain
        clique = []
        if first is not None:
            choices &= edges[first]
            clique.append(first)
        while choices and choices.bit_count() + len(clique) > len(best):
            v = max(indices(choices), key=lambda i: (edges[i] & choices).bit_count())
            clique.append(v)
            choices &= edges[v]
        if len(clique) > len(best):
            best = clique
    return sorted(best)


def maximum(edges):
    """Branch and bound on representatives with distinct neighborhoods."""
    best = greedy(edges)
    reps = {}
    for i, row in enumerate(edges):
        reps.setdefault(row, i)

    def search(clique, pool):
        nonlocal best
        if len(clique) > len(best):
            best = clique
        if len(clique) + pool.bit_count() <= len(best):
            return
        # Greedily color the pool by taking one independent set per pass.
        # A clique uses at most one vertex of each color.
        order = []
        color = 0
        remaining = pool
        while remaining:
            color += 1
            candidates = remaining
            while candidates:
                bit = candidates & -candidates
                v = bit.bit_length() - 1
                order.append((v, color))
                remaining ^= bit
                candidates &= remaining & ~edges[v]
        for v, c in reversed(order):
            if len(clique) + c <= len(best):
                return
            search(clique + [v], pool & edges[v])
            pool ^= 1 << v

    search([], sum(1 << i for i in reps.values()))
    return sorted(best)


def refine(now, after):
    if after is None:
        return now
    d = len(now)
    assert len(after) == 2 * d
    return normalize(zip(now, after[:d], after[d:]))


def failure(now, after):
    """First equal pair with unequal children, if any."""
    d = len(now)
    for b in range(2):
        first = {}
        for x, m in enumerate(now):
            y = first.setdefault(m, x)
            if after[y + d * b] != after[x + d * b]:
                return dict(left=y, right=x, appended=b)
    return None


def certify_clique(n, clique, graphs):
    """Give an explicit extension (width, extra high bits) for each edge.

    A checker rebuilds each direct graph from the integer map. For each
    pair, pick the earliest common suffix witnessing its inconsistency.
    """
    from itertools import combinations

    assert len(set(clique)) == len(clique)
    witnesses = []
    for x, y in combinations(clique, 2):
        for width in sorted(graphs):
            if width < n:
                continue
            ext = next(
                (
                    s
                    for s in range(1 << (width - n))
                    if (graphs[width][x + (s << n)] >> (y + (s << n))) & 1
                ),
                None,
            )
            if ext is not None:
                witnesses.append([x, y, width, ext])
                break
        else:
            raise AssertionError(f"no suffix distinguishes {x} and {y}")
    return dict(lows=clique, edges=witnesses)


def summary(cuts, kind, messages):
    """Bounds at each level for one-step and through-14 updaters."""
    graphs = {n: direct(n, a.peak if kind == "tight" else 2 * n + 1) for n, a in cuts.items()}
    records = {}
    later = profile = saved = None
    for n in sorted(graphs, reverse=True):
        msg = messages[n]
        a = cuts[n]
        profiles = a.messages()["profile"]
        later = lift(graphs[n], later)
        # Either refinement is a valid width-linked family by construction.
        prev_profile, prev_saved = profile, saved
        profile = refine(profiles, profile)
        saved = refine(msg, saved)
        cap = a.peak if kind == "tight" else 2 * n + 1
        assert a.close(profile, cap)["safe"] and a.close(saved, cap)["safe"]
        full = certify_clique(n, maximum(later), graphs)
        assert len(full["lows"]) <= min(len(set(profile)), len(set(saved)))
        row = dict(
            through_end=full, profile_states=len(set(profile)), saved_states=len(set(saved))
        )
        if n + 1 in graphs:
            assert failure(profile, prev_profile) is None
            assert failure(saved, prev_saved) is None
            step = lift(graphs[n], graphs[n + 1])
            row["next"] = certify_clique(n, maximum(step), {i: graphs[i] for i in (n, n + 1)})
            row["next_saved_states"] = len(set(refine(msg, messages[n + 1])))
            row["profile_failure"] = failure(profiles, cuts[n + 1].messages()["profile"])
            row["saved_failure"] = failure(msg, messages[n + 1])
            for m in ["spatial", "scanner", "joint"]:
                assert failure(a.messages()[m], cuts[n + 1].messages()[m]) is None
        records[n] = row
    return records
