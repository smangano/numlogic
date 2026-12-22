"""Weighted-word candidates and credit tables for M11.

The producer adapts Claude's generic construction in claude/machines/cost.py.
It receives the scanner rows and a measurement, with no rule catalogue. The
referee does not rerun the producer. See WEIGHTED.md for evidence semantics.
"""

from collections import deque
from itertools import product

from . import weighted_kernel


_MAX_NODES = 1024


def _nat(n, lower, upper):
    if type(n) is not int or not lower <= n <= upper:
        raise ValueError(f"expected an integer in [{lower}, {upper}]")


def _vector(xs, lengths, lower, upper):
    if type(xs) is not list or len(xs) not in lengths:
        raise ValueError(f"expected a list of length in {lengths}")
    for x in xs:
        _nat(x, lower, upper)


def validate(args):
    """Reject malformed input, including scores without a width guarantee."""
    if type(args) is not dict or set(args) != {
        "weights", "first", "last", "delay", "gap", "extra"
    }:
        raise ValueError("expected weights, first, last, delay, gap and extra")
    _vector(args["weights"], (1, 2, 4, 8, 16, 32), 1, 1024)
    m = len(args["weights"])
    _vector(args["first"], (0, m) if m > 1 else (0,), 0, 1024)
    _vector(args["last"], (0, m), 0, 1024)
    _nat(args["delay"], 0, 4)
    _nat(args["gap"], 1, 4)
    _nat(args["extra"], 0, 3)


def _root(args):
    return 1 if args["first"] else len(args["weights"])


def _advance(args, state, bit):
    m = len(args["weights"])
    v = 2 * state + bit
    i = v % m
    charge = args["weights"][i]
    if m <= v < 2 * m and args["first"]:
        charge += args["first"][i]
    return (v if v < m else m + i), charge


def _cost(args, state, x):
    total = 0
    while x:
        state, charge = _advance(args, state, x & 1)
        total += charge
        x >>= 1
    last = args["last"]
    return total + (last[state % len(last)] if last else 0)


def score(args, x):
    """Evaluate on the shortest word. The empty word still pays its last fee."""
    validate(args)
    if type(x) is not int or x < 0:
        raise ValueError("expected a natural number")
    return _cost(args, _root(args), x)


def _feed(rows, states, bit):
    new = []
    for state in states:
        state, bit = rows[2 * state + bit]
        new.append(state)
    return tuple(new), bit


def _stack(rows, states, x):
    # All states flush within two further zero bits per scanner layer.
    result = 0
    for i in range(x.bit_length() + 2 * len(states)):
        states, bit = _feed(rows, states, (x >> i) & 1)
        result |= bit << i
    return result


def _nonzero(rows, delay):
    """First-stack states from which no finite suffix can produce zero."""
    states = {s for s in product(range(3), repeat=delay) if _stack(rows, s, 0)}
    while True:
        subset = {s for s in states if all(
            bit or t in states for t, bit in (_feed(rows, s, d) for d in (0, 1))
        )}
        if subset == states:
            return states
        states = subset


def _small(rows, args):
    # Test every low intermediate value, even those unreachable after delay.
    for y in range(1 << (args["gap"] + args["extra"])):
        z = y
        for _ in range(args["gap"]):
            z = _stack(rows, (0,), z) >> 1
        if score(args, z) > score(args, y):
            return False
    return True


def produce(rows, args):
    """Build a table by relaxing credit bounds. Failure is inconclusive."""
    validate(args)
    j, k = args["delay"], args["gap"]
    root = _root(args)
    bad = _nonzero(rows, j)

    # Start one scanner layer per discarded wire. The first k wires of the
    # earlier iterate fund the comparison with the later iterate.
    credit = {}
    for p in range(1 << (j + k)):
        a = b = ()
        paid = 0
        x = root
        for i in range(j):
            a, _ = _feed(rows, a + (0,), (p >> i) & 1)
        for i in range(j, j + k):
            a, y = _feed(rows, a, (p >> i) & 1)
            x, charge = _advance(args, x, y)
            paid += charge
            b, _ = _feed(rows, b + (0,), y)
        key = a, b, x, root, args["extra"]
        credit[key] = min(credit.get(key, paid), paid)

    # Keep the smallest available credit over all paths to each node.
    todo = deque(credit)
    visits = 0
    while todo:
        visits += 1
        if visits > 100_000 or len(credit) > _MAX_NODES:
            raise ValueError("weighted credit table exceeded the M11 search limits")
        key = a, b, x, z, skip = todo.popleft()
        z0, charge0 = _advance(args, z, 0)
        if _cost(args, z, 0) > charge0 + _cost(args, z0, 0):
            raise ValueError(f"padding decreases the proposed cost at {key}")
        for d in (0, 1):
            aa, y = _feed(rows, a, d)
            bb, out = _feed(rows, b, y)
            xx, inc = _advance(args, x, y)
            zz, dec = _advance(args, z, out)
            nxt = aa, bb, xx, zz, max(0, skip - 1)
            bound = credit[key] + inc - dec
            if bound < 0:
                raise ValueError(f"insufficient credit at {key} on bit {d}")
            if nxt not in credit or bound < credit[nxt]:
                credit[nxt] = bound
                todo.append(nxt)
            if not skip and y and aa not in bad:
                if _cost(args, z, _stack(rows, b, 1)) > _cost(args, x, 1) + credit[key]:
                    raise ValueError(f"final wire exceeds credit at {key} on bit {d}")

    nodes = [[list(a), list(b), x, z, skip, value]
             for (a, b, x, z, skip), value in credit.items()]
    return {"bad": sorted(map(list, bad)), "nodes": nodes, "small": _small(rows, args)}


def _validate_evidence(args, evidence):
    if type(evidence) is not dict or set(evidence) != {"bad", "nodes", "small"}:
        raise ValueError("expected bad, nodes and small")
    bad, nodes = evidence["bad"], evidence["nodes"]
    j, k = args["delay"], args["gap"]
    if type(evidence["small"]) is not bool:
        raise ValueError("small must be Boolean")
    if type(bad) is not list or len(bad) > 3**j:
        raise ValueError("invalid nonzero suffix set")
    for a in bad:
        _vector(a, (j,), 0, 2)
    if type(nodes) is not list or not 1 <= len(nodes) <= _MAX_NODES:
        raise ValueError("empty or oversized credit table")
    for node in nodes:
        if type(node) is not list or len(node) != 6:
            raise ValueError("expected a six-field node")
        a, b, x, z, skip, credit = node
        _vector(a, (j,), 0, 2)
        _vector(b, (k,), 0, 2)
        _nat(x, 1, 2 * len(args["weights"]) - 1)
        _nat(z, 1, 2 * len(args["weights"]) - 1)
        _nat(skip, 0, args["extra"])
        _nat(credit, 0, 2**31 - 1)


def check(rows, args, evidence):
    """Replay the exact quantified claim independently under the pinned kernel."""
    validate(args)
    _validate_evidence(args, evidence)
    # Encode validated scanner rows, never a supplied machine identifier.
    code = 0
    for i, (state, bit) in enumerate(rows):
        _nat(state, 0, 2)
        _nat(bit, 0, 1)
        code += (2 * state + bit) * 6**i
    if len(rows) != 6:
        raise ValueError("expected the six scanner rows")
    weighted_kernel.replay(code, args, evidence)
