"""D2.21 public, deterministic search. Inputs are the D2.20 task and plan.

This module has no imports from the proof compiler or the completion library.
An edge of -1 stops before the current bit. Otherwise divmod(edge, 2)
gives the successor and charge. A zero-padded reader must eventually stop
on the infinite zero tail from every working state.
"""

from itertools import product

from . import d220search, scanner


LIMIT = 4096
STRIDES = 8
COEFFICIENTS = 9


def read(edges, q, word, length):
    """Exactly length bits, even if some are zero. A premature stop fails."""
    cost = 0
    for _ in range(length):
        edge = edges[2*q + word % 2]
        if edge < 0:
            return None
        q, pay = divmod(edge, 2)
        cost += pay
        word //= 2
    return q, cost


def total(edges):
    n = len(edges)//2
    return all(read(edges, q, 0, n) is None for q in range(n))


def measure(edges, q, word, padded):
    cost = 0
    for _ in range(word.bit_length() + (len(edges)//2 if padded else 0)):
        edge = edges[2*q + word % 2]
        if edge < 0:
            return cost
        q, pay = divmod(edge, 2)
        cost += pay
        word //= 2
    if padded:
        raise ValueError("reader fails to stop on zero padding")
    return cost


def gain(edges, entry, block, width, padded):
    """Sufficient conditions for a constant positive increment on every W."""
    size = 1 << width
    delta = None
    for r, a in block["map"]:
        bits, s = divmod(a, size)
        path = read(edges, entry[s], bits, block["length"])
        if path is None or path[0] != entry[r] or path[1] == 0:
            return None
        if delta is not None and delta != path[1]:
            return None
        delta = path[1]
        if measure(edges, entry[s], bits, padded) != measure(edges, entry[r], 0, padded) + delta:
            return None
    return delta


def readers(width, block, padded):
    residues = sorted(r for r, _ in block["map"])
    tested = defined = 0
    fits = []
    for n in (1, 2):
        for edges in product(range(-1, 2*n), repeat=2*n):
            ok = not padded or total(edges)
            for start in product(range(n), repeat=len(residues)):
                tested += 1
                if not ok:
                    continue
                defined += 1
                delta = gain(edges, dict(zip(residues, start)), block, width, padded)
                if delta is not None:
                    live = sum(read(edges, q, z, 8) is not None
                               for q in start for z in range(256))
                    fits.append(dict(edges=list(edges), start=list(start), gain=delta, live=live))
    fits.sort(key=lambda r: (r["live"], -r["gain"], len(r["edges"]), r["start"], r["edges"]))
    return dict(tested=tested, defined=defined, fits=fits)


def depth(block, width, x):
    """Number of consecutive removals. Return zero outside the image."""
    inverse = {a: r for r, a in block["map"]}
    bits = width + block["length"]
    k = 0
    while (x % (1 << bits)) in inverse:
        y = ((x >> bits) << width) + inverse[x % (1 << bits)]
        if y >= x:
            raise ValueError("depth requires strictly expanding insertions")
        k += 1
        x = y
    return k


def challenges(traces, score, charge):
    """Find the first concrete refutation of each stride and window claim."""
    output = []
    for a in range(COEFFICIENTS):
        unresolved = {(j, rule) for j in range(1, STRIDES+1) for rule in ("start", "window")}
        found = {}
        for row in traces:
            x = row[0]
            values = [score[v] + a * charge[v] for v in row]
            previous = values[0]
            for j, lhs in enumerate(values[1:], 1):
                for rule, rhs in (("start", values[0]), ("window", previous)):
                    if lhs > rhs and (j, rule) in unresolved:
                        unresolved.remove((j, rule))
                        found[j, rule] = x, lhs, rhs
                previous = max(previous, lhs)
            if not unresolved:
                break
        for j in range(1, STRIDES+1):
            for rule in ("start", "window"):
                x, lhs, rhs = found.get((j, rule), (None, None, None))
                output.append(dict(a=a, j=j, rule=rule, x=x, lhs=lhs, rhs=rhs))
    return output


def search(task, plan):
    """Public control only. Do not use an unverified stored witness."""
    table = scanner.table(task["rows"])
    args = d220search.search(task["rows"], plan)["args"]
    if not args or "counter" not in args:
        raise ValueError("no neutral insertion")
    width, block, d = args["width"], args["blocks"][1], args["counter"]
    size = 1 << width
    residues = sorted(r for r, _ in block["map"])
    if len({a for _, a in block["map"]}) != len(residues) or any(
            a <= r for r, a in block["map"]):
        raise ValueError("expected an injective expanding insertion")
    arms = {mode: readers(width, block, mode == "padded") for mode in ("finite", "padded")}
    traces = [scanner.orbit(table, x, STRIDES) for x in range(LIMIT) if x % size in residues]
    words = {x for row in traces for x in row}
    charge = {x: d220search.score(d, x % 2, x >> width) for x in words}
    depths = {x: depth(block, width, x) for x in words}
    for mode, arm in arms.items():
        arm["challenges"] = []
        if arm["fits"]:
            reader = arm["fits"][0]
            entry = dict(zip(residues, reader["start"]))
            scores = {x: measure(reader["edges"], entry[x % size], x >> width, mode == "padded")
                      for x in words}
            arm["challenges"] = challenges(traces, scores, charge)
    deltas = [max(depths[v] for v in row) - depths[row[0]] for row in traces]
    sample = dict(limit=LIMIT, ticks=STRIDES, starts=len(traces),
                  rises=sum(v > 0 for v in deltas), largestRise=max(deltas),
                  firstLargest=traces[deltas.index(max(deltas))],
                  width=challenges(traces, {x: x.bit_length() for x in words}, charge),
                  depth=challenges(traces, depths, charge))
    return dict(version="D2.21", rows=task["rows"], width=width, block=block, counter=d,
                arms=arms, sample=sample)
