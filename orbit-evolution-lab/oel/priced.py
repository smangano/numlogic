"""M14 exact all-input checks for deterministic finite-state prices.

The price and telescoping inequalities follow claude/automata/wdfa.py and
check_wdfa.py. Here the two prefix quantities from M11's binary product
replace guesses about the two word endings. No optimizer or search result
is trusted. An accepted packet proves P(F^gap(x)) <= P(x) for all x.
Positive bit charges bound the width by P, so each time class modulo gap
is bounded by its initial price, and the entire orbit eventually repeats.
"""

from collections import defaultdict

from .products import _scanner, _wire


_MAX_PRICE = 10**9
# At most two legal-stop flags, two quantities, four states per scanner
# (including waiting), and five states per price reader.
_MAX_NODES = 2 * 2 * 4**2 * 5**2


def validate(args, *, max_states=5):
    if type(args) is not dict or set(args) != {"next", "pay", "end", "gap"}:
        raise ValueError("expected next, pay, end and gap")
    if type(args["gap"]) is not int or args["gap"] not in (1, 2):
        raise ValueError("expected a gap of one or two")
    if type(max_states) is not int or not 1 <= max_states <= 24:
        raise ValueError("invalid state budget")
    if type(args["end"]) is not list or not 1 <= len(args["end"]) <= max_states:
        raise ValueError("reader exceeds the state budget or is empty")
    n = len(args["end"])
    for field, size, lo, hi in (("next", 2*n, 0, n-1), ("pay", 2*n, 1, _MAX_PRICE),
                                ("end", n, 0, _MAX_PRICE)):
        values = args[field]
        if (type(values) is not list or len(values) != size or
                any(type(v) is not int or not lo <= v <= hi for v in values)):
            raise ValueError(f"invalid price reader field {field}")


def _binding(rows, args, max_states=5):
    validate(args, max_states=max_states)
    return [*_scanner(rows), args["gap"], len(args["end"]),
            *args["next"], *args["pay"], *args["end"]]


def _clock(rows, wires, bit):
    following = []
    for q in wires:
        q, bit = _wire(rows, q, bit)
        following.append(q)
    return tuple(following), bit


def _edges(rows, args, node):
    """Each node bounds one of two image costs minus input bit costs.

    Full (0) pays for every image digit received. Trimmed (1) stops at
    the last image one including its end fee, or pays end[0] for zero.
    A new one replaces trimmed with full plus the new end fee.
    """
    _, *wires, s, t, trimmed = node
    for b in (0, 1):
        following, out = _clock(rows, wires, b)
        source = 2*s + b
        step = -args["pay"][source]
        u = args["next"][source]
        if out is None:
            yield (b, *following, u, t, trimmed), step
            continue
        target = 2*t + out
        v = args["next"][target]
        if not trimmed:
            full = step + args["pay"][target]
            yield (b, *following, u, v, 0), full
            if out:
                yield (b, *following, u, v, 1), full + args["end"][v]
        elif not out:
            yield (b, *following, u, v, 1), step


def _finish(rows, args, node):
    """Suffix charge if this quantity determines a complete comparison."""
    stop, *wires, s, t, trimmed = node
    if not stop:
        return None
    # Zero or a word ending at a one is canonical. No padding is priced
    # on the input. Each scanner layer adds at most two raw output bits.
    cost, last = 0, None
    for _ in range(2 * args["gap"]):
        wires, bit = _clock(rows, wires, 0)
        if bit is not None:
            cost += args["pay"][2*t + bit]
            t = args["next"][2*t + bit]
            if bit:
                last = cost + args["end"][t]
    if trimmed and last is None:
        return -args["end"][s]
    if not trimmed and last is not None:
        return last - args["end"][s]
    return None


def _closure(starts, graph):
    seen = set(starts)
    todo = list(seen)
    while todo:
        for v in graph[todo.pop()]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
    return seen


def _graph(rows, args):
    initial = (1, *([-1] * args["gap"]), 0, 0)
    roots = {(*initial, 0): 0, (*initial, 1): args["end"][0]}
    todo = list(roots)
    seen = set(todo)
    edges, ends, back = [], {}, defaultdict(list)
    for u in todo:
        charge = _finish(rows, args, u)
        if charge is not None:
            ends[u] = charge
        for v, weight in _edges(rows, args, u):
            edges.append((u, v, weight))
            back[v].append(u)
            if v not in seen:
                seen.add(v)
                todo.append(v)
    # A full cost can grow indefinitely on padding that is never part of
    # a canonical output. Keep just the paths that can reach an endpoint.
    live = _closure(ends, back)
    return ({u: c for u, c in roots.items() if u in live},
            [(u, v, w) for u, v, w in edges if v in live], ends, sorted(live))


def produce(rows, args, *, max_states=5):
    """Find the tightest prefix bounds by integer longest-path relaxation."""
    binding = _binding(rows, args, max_states)
    roots, edges, ends, nodes = _graph(rows, args)
    best = dict(roots)
    for _ in nodes:
        changed = False
        for u, v, w in edges:
            if u in best and (v not in best or best[u] + w > best[v]):
                best[v] = best[u] + w
                changed = True
        if not changed:
            break
    else:
        raise ValueError("positive price cycle on a path to completion")
    if any(best[u] + w > 0 for u, w in ends.items()):
        raise ValueError("price rises on a complete word")
    return {"binding": binding, "nodes": [[*u, best[u]] for u in nodes]}


def check(rows, args, body, *, max_states=5):
    """Check all local inequalities without solving for the credits."""
    binding = _binding(rows, args, max_states)
    limit = 2 * 2 * 4**2 * max_states**2
    if type(body) is not dict or set(body) != {"binding", "nodes"}:
        raise ValueError("expected price binding and nodes")
    data = body["binding"]
    if (type(data) is not list or len(data) != len(binding) or
            any(type(v) is not int for v in data) or data != binding):
        raise ValueError("wrong price claim or scanner")
    entries = body["nodes"]
    if type(entries) is not list or not 1 <= len(entries) <= limit:
        raise ValueError("invalid price certificate size")
    roots, edges, ends, nodes = _graph(rows, args)
    if len(entries) != len(nodes):
        raise ValueError("incomplete price graph")
    bound = {}
    for u, row in zip(nodes, entries):
        if (type(row) is not list or len(row) != len(u) + 1 or
                any(type(v) is not int for v in row) or tuple(row[:-1]) != u or
                abs(row[-1]) > 2 * limit * _MAX_PRICE):
            raise ValueError("invalid price node or credit")
        bound[u] = row[-1]
    if any(bound[u] != c for u, c in roots.items()):
        raise ValueError("incorrect initial price")
    if any(bound[u] + c > 0 for u, c in ends.items()):
        raise ValueError("price bound fails at a word ending")
    tight = defaultdict(list)
    for u, v, weight in edges:
        if bound[u] + weight > bound[v]:
            raise ValueError("price bound fails on an edge")
        if bound[u] + weight == bound[v]:
            tight[u].append(v)
    # Each advertised bound must also be attained by some prefix. This
    # rejects arbitrary slack even when it would still prove the theorem.
    if len(_closure(roots, tight)) != len(nodes):
        raise ValueError("unattained price bound")
