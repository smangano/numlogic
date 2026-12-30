"""D2.9. Myhill–Nerode conflicts on partial observations of scanner 14031.

A low prefix includes its length. The high completion h is always positive,
so the prefix may end in any number of zero bits without changing the
length observed by a deterministic reader.
"""
from collections import Counter
from functools import lru_cache
import json

from . import d2journal, d28, d29lean, d29verify, scanner

FORMAT = "oel.d29.routes.v1"
CODE = 14031
LIMIT = 1024
WIDTHS = range(4, 17)
MODES = ("route", "clock")
BRANCHES = 50_000


def observe(tick, x, cap=LIMIT):
    """(exit, elapsed) on a first hit. Status 3 denotes another cycle, 0 a timeout."""
    if type(x) is not int or x <= 0:
        raise ValueError("expected a positive seed")
    seen = {x}
    for t in range(1, cap+1):
        y = tick(x)
        if not y:
            if x not in (1, 2):
                raise RuntimeError("unexpected positive predecessor of zero")
            return x, t
        if y in seen:
            return 3, t
        seen.add(y)
        x = y
    return 0, cap


def census(width, rows):
    tick = lru_cache(maxsize=None)(lambda x: scanner.tick(rows, x))
    return [(0, 0)] + [observe(tick, x) for x in range(1, 1 << width)]


def profiles(data, n, k, mode):
    """Return distinct partial label vectors, represented as disjoint bit sets.

    Identical rows have the same neighbors and cannot conflict with each
    other. Keep one representative even across different cuts. No output
    is inferred from a blank cell.
    """
    rows = {}
    for p in range(1 << k):
        masks = [0, 0, 0]
        for h in range(1, 1 << (n-k)):
            end, ticks = data[p + (h << k)]
            if end in (1, 2):
                label = end-1 if mode == "route" else (-ticks) % 3
                masks[label] |= 1 << h
        rows.setdefault(tuple(masks), (k, p))
    return rows


def conflict(a, b):
    """Bit h is set iff both completions are labeled and the labels differ."""
    return (a[0] & (b[1] | b[2])) | (a[1] & (b[0] | b[2])) | (a[2] & (b[0] | b[1]))


def graph(rows):
    masks = list(rows)
    adj = [0]*len(rows)
    for i, a in enumerate(masks):
        for j in range(i):
            if conflict(a, masks[j]):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def members(mask):
    while mask:
        i = mask & -mask
        yield i.bit_length()-1
        mask ^= i


def _color(adj, order):
    """Color in the given order. Each bit set contains mutually compatible vertices."""
    colors = []
    for i in order:
        for j, part in enumerate(colors):
            if not part & adj[i]:
                colors[j] |= 1 << i
                break
        else:
            colors.append(1 << i)
    return colors


def _saturation(adj):
    remaining = (1 << len(adj))-1
    used = [0]*len(adj)
    colors = []
    while remaining:
        i = max(members(remaining), key=lambda v: (used[v].bit_count(), adj[v].bit_count()))
        j = ((used[i]+1) & ~used[i]).bit_length()-1
        if j == len(colors):
            colors.append(0)
        colors[j] |= 1 << i
        remaining ^= 1 << i
        for v in members(remaining & adj[i]):
            used[v] |= 1 << j
    return colors


def bounds(rows, initial=()):
    """A clique lower bound and a coloring upper bound on *this graph* only.

    The search budget affects neither certificate. Do not use a coloring as
    a reader: deterministic transitions can force further distinctions.
    """
    adj = graph(rows)
    vertices = list(rows.values())
    order = sorted(range(len(adj)), key=lambda i: -adj[i].bit_count())
    colors = min((_saturation(adj), _color(adj, order), _color(adj, range(len(adj)))), key=len)
    best = list(initial)
    if len(set(best)) != len(best) or not all(
            0 <= v < len(adj) and all(adj[v] >> u & 1 for u in best if u != v) for v in best):
        raise RuntimeError("invalid initial clique")
    universe = (1 << len(adj))-1
    choices = universe
    greedy = []
    while choices:
        i = max(members(choices), key=lambda v: (adj[v] & choices).bit_count())
        greedy.append(i)
        choices &= adj[i]
    if len(greedy) > len(best):
        best = greedy
    visits = 0

    def expand(stack, pool):
        nonlocal best, visits
        if len(best) == len(colors) or visits >= BRANCHES:
            return
        visits += 1
        # Each independent color class contributes at most one vertex.
        parts = _color(adj, (i for i in order if pool >> i & 1))
        for j in reversed(range(len(parts))):
            if len(stack)+j+1 <= len(best):
                return
            for i in members(parts[j]):
                if visits >= BRANCHES or len(best) == len(colors):
                    return
                nxt = stack+[i]
                if len(nxt) > len(best):
                    best = nxt
                pool ^= 1 << i
                rest = pool & adj[i]
                if len(nxt) + rest.bit_count() > len(best):
                    expand(nxt, rest)

    expand([], universe)
    if any(part & adj[i] for part in colors for i in members(part)):
        raise RuntimeError("invalid coloring")
    proof = dict(prefixes=[list(vertices[i]) for i in sorted(best)], upper=len(colors),
                 profiles=len(rows), edges=sum(m.bit_count() for m in adj)//2, branches=visits)
    return proof, colors


def panel(data, n, audit=None):
    counts = Counter(r for r, _ in data[1:1 << n])
    case = dict(width=n, counts=[counts[i] for i in (1, 2, 3, 0)], cuts=[dict(k=k) for k in range(n)])
    for mode in MODES:
        merged, start = {}, []
        for cut in case["cuts"]:
            k = cut["k"]
            rows = profiles(data, n, k, mode)
            result, colors = bounds(rows)
            if audit is not None:
                d29verify.check_coloring(audit, n, mode, k, result, colors)
            cut[mode] = len(result["prefixes"])
            cut[mode+"Proof"] = result
            for key, vertex in rows.items():
                merged.setdefault(key, vertex)
            if cut[mode] > len(start):
                index = {v: i for i, v in enumerate(merged)}
                keys = {p: m for m, p in rows.items()}
                start = [index[keys[tuple(p)]] for p in result["prefixes"]]
        case[mode], colors = bounds(merged, start)
        if audit is not None:
            d29verify.check_coloring(audit, n, mode, None, case[mode], colors)
    return case


def build(audit=None):
    rows = d28.decode(CODE)
    data = census(max(WIDTHS), scanner.table(rows))
    if audit is not None and data != audit:
        raise ValueError("independent orbit checks disagree")
    cases = [panel(data, n, audit) for n in WIDTHS]
    return dict(format=FORMAT, code=CODE, rows=rows, limit=LIMIT, cases=cases)


def encode(report):
    head = json.dumps({k: v for k,v in report.items() if k != "cases"}, separators=(",", ":"))
    cases = ",\n".join(json.dumps(c, separators=(",", ":")) for c in report["cases"])
    return head[:-1] + ',"cases":[\n' + cases + "\n]}\n"


def verify(submitted, *, replay=False, export=False):
    """Recompute the fixed sample, certify cliques and colorings, then optionally replay Lean."""
    data = d29verify.verify(submitted)
    expected = build(audit=data)
    if d2journal.encode(submitted) != d2journal.encode(expected):
        raise ValueError("the saved results do not reproduce the fixed D2.9 comparison")
    if replay or export:
        source = d29lean.replay(expected, data)
        if export:
            return source
    top = expected["cases"][-1]
    return dict(seeds=len(data)-1, graphs=2*sum(n+1 for n in WIDTHS),
                route=len(top["route"]["prefixes"]), clock=len(top["clock"]["prefixes"]),
                replayed=replay or export)
