"""Finite lower certificates for clause counts in the D2.4 generator grammar.

An inductive hypothesis holds on every reachable point. It excludes every
point from which a word violates L <= R, even at arbitrary helper values.
Failure to separate finite samples proves a lower bound. Separation alone
does not prove induction. Independent evidence supplies the upper bound.
"""
from functools import cache
from itertools import product

from . import d24lang as lang, d24search as grammar

_GRID = [(s, l, r) for s in (0, 1) for l in range(-4, 7) for r in range(l, 7)]
_INDEX = {p: i for i, p in enumerate(_GRID)}
_POINTS = [(*p, h) for p in _GRID for h in (-1, 0, 1)]
_MIN, _MAX = min(grammar.BOUNDS), max(grammar.BOUNDS)


def bad_states(task):
    """Give each bad grid triple its shortest, lexicographically first witness."""
    lang.validate_task(task)
    result = []
    for s, l, r in _GRID:
        step = [lang.advance(task, lang.ZERO, (s, l, r, 0), b) for b in (0, 1)]
        for b, (_, x, y, _) in enumerate(step):
            if x > y:
                result.append([s, l, r, [b]])
                break
        else:
            for a, b in product((0, 1), repeat=2):
                _, x, y, _ = lang.advance(task, lang.ZERO, step[a], b)
                if x > y:
                    result.append([s, l, r, [a, b]])
                    break
    return result


def _prefixes(task, aux):
    nodes = [task["start"] + [0]]
    for i in range(15):  # Children of every word of length zero through three.
        nodes.extend(lang.advance(task, aux, nodes[i], bit) for bit in (0, 1))
    return nodes


@cache
def _truth():
    """Precompute which of the 396 grid points each single clause admits."""
    result = {}
    for v in grammar.VECTORS:
        for guard in (-1, 0, 1):
            masks = {}
            for m in (0, 2, 3):
                for d in (range(m) if m else grammar.BOUNDS):
                    atom = [(guard, *v, m, d)]
                    masks[m, d] = sum(1 << i for i, p in enumerate(_POINTS)
                                      if lang.holds(atom, p))
            result[v, guard] = masks
    return result


def _masks(positive, bad):
    """Return enough admitted single-clause masks to attain the minimum."""
    table = _truth()
    groups = [[], []]
    for s, l, r, h in positive:
        groups[s].append((l, r, h))
    result = {bad}  # Empty conjunction.
    for v in grammar.VECTORS:
        a, b, c = v
        values = [[a*l + b*r + c*h for l, r, h in g] for g in groups]
        for guard, xs in enumerate([*values, values[0]+values[1]]):
            tests = table[v, -1 if guard == 2 else guard]
            if not xs:  # A vacuous guard allows all residues and bounds.
                result.update(mask & bad for mask in tests.values())
                continue
            # For a fixed normal and guard every weaker inequality admits
            # a superset of the negatives, even after any second clause.
            bound = min(_MAX, min(xs))
            if bound >= _MIN:
                result.add(tests[0, bound] & bad)
            for m in (2, 3):
                d = xs[0] % m
                if all(x % m == d for x in xs):
                    result.add(tests[m, d] & bad)
    return result


def _missed(masks, clauses):
    if clauses == 1:
        return min(map(int.bit_count, masks))
    # Include the empty conjunction in masks. Any single mask may also be
    # paired with itself. Supersets cannot improve the best intersection.
    minimal = []
    best = min(map(int.bit_count, masks))
    for mask in sorted(masks, key=int.bit_count):
        if any(mask & other == other for other in minimal):
            continue
        for other in minimal:
            size = (mask & other).bit_count()
            if size < best:
                if size == 0:
                    return 0
                best = size
        minimal.append(mask)
    return best


def certify(task, k):
    """Return a lower certificate for k extra clauses, or None if inconclusive."""
    if type(k) is not int or not 1 <= k <= 3:
        raise ValueError("expected one, two or three extra clauses")
    negatives = bad_states(task)
    points = _prefixes(task, lang.ZERO)
    if not negatives or any(l > r for _, l, r, _ in points):
        return None
    bad = sum(7 << (3*_INDEX[s, l, r]) for s, l, r, _ in negatives)
    closest = bad.bit_count()
    if k > 1:
        # Each conjunction uses one shared helper. Every helper covers clauses
        # with c = 0 as well, so the no-helper case needs no additional pass.
        for aux in grammar.AUX:
            masks = _masks(_prefixes(task, aux), bad)
            closest = min(closest, _missed(masks, k-1))
            if not closest:
                return None
    return dict(bad=len(negatives), positives=len(points), lower=k,
                helpers=len(grammar.AUX), closest=closest)
