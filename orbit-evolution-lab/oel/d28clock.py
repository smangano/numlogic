"""Synthesize cyclic labels on an unknown binary reader, D2.8.

The product takes only the scanner table and a transition structure. It
records every required edge between final states, with one actual input
per edge. No modulus, benchmark, guess about cycles or seed sample is
needed for this calculation.
"""
from . import scanner
from .rank_search import shapes

SCOPES = ("positive", "moving")
MODULI = range(2, 7)
SIZES = range(1, 5)


def eligible(scope, x, y):
    if scope not in SCOPES:
        raise ValueError("unknown clock domain")
    return x > 0 if scope == "positive" else x != y


def read(dest, x):
    if type(x) is not int or x < 0:
        raise ValueError("expected a natural input")
    a = 0
    while x:
        a = dest[2*a + x%2]
        x //= 2
    return a


def product(rows, dest):
    """BFS after discarding the first emission. Never stop on a high zero.

    q is the scanner, a reads the input, t reads all retained emissions
    and r stops at the last 1, trimming the canonical image. The last
    input bit awaits comparison with the next emission. A prior mismatch
    cannot be erased. Each representative stores both its value and its
    place, since intermediate prefixes can end with arbitrarily many 0s.
    """
    todo = [(rows[b][0], dest[b], 0, 0, b, False) for b in (0, 1)]
    via = {p: (b, 2) for b, p in enumerate(todo)}
    pos, moving = {}, {}
    zero = scanner.tick(rows, 0)
    if zero:
        moving[0, read(dest, zero)] = 0
    for p in todo:
        q, a, t, r, prev, diff = p
        x, place = via[p]
        if prev:
            # Flush before trimming. At this cut only the pending one
            # and the two-bit flush remain to be compared for equality.
            q0, lo = rows[2*q]
            hi = rows[2*q0][1]
            u = dest[2*t+lo]
            end = dest[2*u+1] if hi else (u if lo else r)
            pos.setdefault((a, end), x)
            if diff or lo != 1 or hi:
                moving.setdefault((a, end), x)
        for bit in (0, 1):
            state, d = rows[2*q+bit]
            v = dest[2*t+d]
            nxt = (state, dest[2*a+bit], v, v if d else r, bit, diff or prev != d)
            if nxt not in via:
                todo.append(nxt)
                via[nxt] = x + place*bit, 2*place
    return todo, {"positive": pos, "moving": moving}


def labels(n, edges, g):
    """Solve residue differences by propagation, with one free origin per component."""
    adj = [[] for _ in range(n)]
    for a, b in edges:
        if a == b:
            return None
        adj[a].append((b, 1))
        adj[b].append((a, -1))
    values = [None]*n
    for root in range(n):
        if values[root] is not None:
            continue
        values[root] = 0
        todo = [root]
        for a in todo:
            for b, d in adj[a]:
                v = (values[a]+d) % g
                if values[b] is None:
                    values[b] = v
                    todo.append(b)
                elif values[b] != v:
                    return None
    return values


def _cycles(rows):
    """Small actual return words for an optional stronger negative answer."""
    found = set()
    for start in [*range(256), 138, 12000]:
        path, seen = [], {}
        x = start
        for _ in range(513):
            if x in seen:
                cycle = path[seen[x]:]
                j = cycle.index(min(cycle))
                found.add(tuple(cycle[j:] + cycle[:j]))
                break
            if len(path) == 512:
                break
            seen[x] = len(path)
            path.append(x)
            x = scanner.tick(rows, x)
    return sorted(found, key=lambda c: (len(c), c))


def obstruction(rows, scope, g, limit):
    """Find a common finite set of failed comparisons for all sizes ≤ limit.

    If previous seeds permit a labeling on this structure, add edges
    contradicting it, recomputing the labeling until there is none.
    No candidate is excluded by a prefix which cannot actually stop.
    """
    seeds = {}
    for n in range(1, limit+1):
        for dest in shapes(n):
            edges = {(read(dest, x), read(dest, y)) for x, y in seeds.items()}
            lab = labels(n, edges, g)
            if lab is None:
                continue
            _, pairs = product(rows, dest)
            # Joining two components can rotate labels on one of them.
            # Revisit skipped edges until every edge holds or none can fit.
            while lab is not None:
                before = len(edges)
                for (a, b), x in pairs[scope].items():
                    if lab[b] == (lab[a]+1) % g:
                        continue
                    seeds[x] = scanner.tick(rows, x)
                    edges.add((a, b))
                    lab = labels(n, edges, g)
                    if lab is None:
                        break
                if len(edges) == before:
                    raise RuntimeError("miss contradicts a valid clock")
    return sorted(seeds)


def search(data):
    """Counts refer to viable structures, even if several labelings work."""
    rows = scanner.table(data)
    trials = {(scope, g): dict(scope=scope, g=g, counts=[0]*4, reader=None,
                               nodes=0, cycle=None, seeds=[], lower=[])
              for scope in SCOPES for g in MODULI}
    for n in SIZES:
        for dest in shapes(n):
            nodes, pairs = product(rows, dest)
            for scope in SCOPES:
                edges = pairs[scope]
                if any(a == b for a, b in edges):
                    continue
                for g in MODULI:
                    lab = labels(n, edges, g)
                    if lab is None:
                        continue
                    trial = trials[scope, g]
                    trial["counts"][n-1] += 1
                    if trial["reader"] is None:
                        trial.update(reader=dict(next=list(dest), labels=lab), nodes=len(nodes))

    # Explanations only. Neither cycles nor finite seed constraints enter synthesis.
    cycles = _cycles(rows)
    for (scope, g), trial in trials.items():
        if trial["reader"]:
            n = len(trial["reader"]["labels"])
            trial["lower"] = obstruction(rows, scope, g, n-1)
            continue
        for cycle in cycles:
            if len(cycle) % g and all(eligible(scope, x, cycle[(i+1) % len(cycle)])
                                      for i, x in enumerate(cycle)):
                trial["cycle"] = list(cycle)
                break
        else:
            trial["seeds"] = obstruction(rows, scope, g, max(SIZES))
    return list(trials.values())
