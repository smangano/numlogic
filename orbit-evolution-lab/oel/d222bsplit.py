"""D2.22b. Grow a reader using finite obstructions, fit it on all words."""
from fractions import Fraction
import json
from math import gcd, lcm
from random import Random
import re
import subprocess
from time import monotonic

from . import d213fit, d222search, d222tasks, priced

CODES = (315, 5022, 13814, 13815, 13820, 14247, 17169, 28706, 28935, 40338, 40374, 40554)
CAP, SEED, BEAM = 24, 222, 12


def tasks():
    """Subtract the two sets of checked hits from the fixed public list."""
    base = d222tasks.HERE
    original = json.loads((base / "report.json").read_text())["results"]
    review = json.loads((base / "review.json").read_text())
    covered = {r["code"] for r in original if r["direct"] or r["price"] or r["window"]}
    covered.update(r["code"] for r in review if r["fixed"] or r["memory"])
    remaining = [t for t in d222tasks.check()["tasks"] if t["code"] not in covered]
    if tuple(t["code"] for t in remaining) != CODES:
        raise ValueError("public D2.22b remainder changed")
    return remaining


def canonical(shape):
    """Remove unreachable states. Return new edges and new-to-old state names."""
    order = [0]
    index = {0: 0}
    edges = []
    for q in order:
        for v in shape[2*q:2*q+2]:
            if v not in index:
                index[v] = len(order)
                order.append(v)
            edges.append(index[v])
    return tuple(edges), tuple(order)


def children(shape, rng=None):
    """Split one state, keeping reset 0, and report the quotient map.

    Outgoing edges of the clone agree after projection. A self-loop in
    the quotient has two independent source rows in the child.
    """
    rng = Random(SEED) if rng is None else rng
    n = len(shape)//2
    seen = set()
    for q in range(n):
        base = shape + shape[2*q:2*q+2]
        incoming = [i for i, v in enumerate(base) if v == q]
        masks = range(1 << len(incoming))
        if len(incoming) > 8:
            masks = rng.sample(masks, 256)
        for mask in masks:
            if not mask:
                continue
            edges = list(base)
            for j, i in enumerate(incoming):
                if mask >> j & 1:
                    edges[i] = n
            child, order = canonical(edges)
            if len(order) == n+1 and child not in seen:
                seen.add(child)
                yield child, tuple(q if v == n else v for v in order)


def suffix(shape, k):
    """Pair the scanner with its last k digits, initially zero."""
    order = [(0, 0)]
    names = {order[0]: 0}
    edges = []
    for q, digits in order:
        for b in (0, 1):
            v = shape[2*q+b], (2*digits+b) % (1 << k)
            if v not in names:
                names[v] = len(order)
                order.append(v)
            edges.append(names[v])
    return tuple(edges)


def delta(shape, x, y):
    """Output minus input in width, transition counts and final indicators."""
    change = [y.bit_length()-x.bit_length()] + [0]*(3*(len(shape)//2))
    for word, sign in ((x, -1), (y, 1)):
        q = 0
        while word:
            i = 2*q+(word & 1)
            change[1+i] += sign
            q = shape[i]
            word >>= 1
        change[1+len(shape)+q] += sign
    return tuple(change)


def weighted(shape, pairs, weights):
    """Integer replay of a dual combination, independent of the pivots."""
    total = [0]*(1+3*(len(shape)//2))
    for x, w in weights:
        for i, d in enumerate(delta(shape, x, pairs[x])):
            total[i] += w*d
    return total


def witness(shape, pairs):
    """The witness is in *input* coordinates even after deduplicating rows."""
    unique = {}
    for x, y in pairs:
        d = delta(shape, x, y)
        if d[0] > 0 and min(d) >= 0:
            return [[x, 1]]
        unique.setdefault(d, x)
    if not any(row[0] > 0 for row in unique):
        return []
    weights = d222search.separating_sum(list(unique))
    if not weights:
        return []
    inputs = list(unique.values())
    result = [[inputs[i], weight] for i, weight in weights]
    total = weighted(shape, dict(pairs), result)
    if total[0] <= 0 or min(total) < 0 or any(w <= 0 for _, w in result):
        raise ArithmeticError("invalid finite price obstruction")
    return result


def score(shape, samples, obstructions):
    """Count separated parent witnesses, then prefer larger normalized deficits."""
    margins = []
    for gap, weights in obstructions.items():
        deficit = -min(weighted(shape, samples[gap], weights))
        if deficit > 0:
            margins.append(Fraction(deficit, sum(w for _, w in weights)))
    return len(margins), sum(margins)


def _integers(names, model):
    # Linear rational arithmetic. All charges are nonnegative. Reject
    # truncated decimals, missing values, reordered variables or junk.
    atom = r"[0-9]+(?:\.0)?"
    value = rf"({atom}|\(/\s+{atom}\s+{atom}\))"
    pattern = "".join(rf"\({name}\s+{value}\)\s*" for name in names)
    match = re.fullmatch(r"sat\s+\(\s*" + pattern + r"\)", model.strip())
    if not match:
        raise RuntimeError("unexpected Z3 rational charges")
    prices = []
    for v in match.groups():
        if v.startswith("("):
            num, den = v[2:-1].split()
            prices.append(Fraction(num)/Fraction(den))
        else:
            prices.append(Fraction(v))
    scale = lcm(*(p.denominator for p in prices))
    scaled = [int(p*scale) for p in prices]
    divisor = gcd(*scaled)
    return [v//divisor for v in scaled]


def _solve(query, deadline):
    left = deadline - monotonic()
    if left <= 0:
        raise TimeoutError
    try:
        r = subprocess.run(["z3", "-in", "-smt2"], input=query, capture_output=True,
                           text=True, timeout=min(2, left))
    except subprocess.TimeoutExpired:
        raise TimeoutError from None
    if r.returncode or r.stderr:
        raise RuntimeError(f"Z3 price fit failed {r.stderr[:300]} {r.stdout[:300]}")
    if r.stdout.strip() == "unknown":
        raise TimeoutError
    return r.stdout.strip()


def fit(table, shape, gap, deadline):
    """Solve for arbitrary rational charges. None means solver-infeasible."""
    k = len(shape)
    args = dict(next=list(shape), pay=[1]*k, end=[0]*(k//2), gap=gap)
    priced.validate(args, max_states=CAP)
    names = [d213fit._Term(f"c{i}") for i in range(k+k//2)]
    symbolic = dict(args, pay=names[:k], end=names[k:])
    query = "\n".join(d213fit._constraints(table, symbolic, names, rational=True)) + "\n(check-sat)\n"
    verdict = _solve(query, deadline)
    if verdict == "unsat":
        return None
    if verdict != "sat":
        raise RuntimeError("unexpected price fit verdict")
    charges = _integers(names, _solve(query + f"(get-value ({' '.join(names)}))\n", deadline))
    if max(charges) > priced._MAX_PRICE:
        raise OverflowError("model exceeds checker charge limit")
    args.update(pay=charges[:k], end=charges[k:])
    evidence = priced.produce(table, args, max_states=CAP)
    priced.check(table, args, evidence, max_states=CAP)
    return args
