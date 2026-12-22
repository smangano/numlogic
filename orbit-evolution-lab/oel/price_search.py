"""M14 synthesis from six rows. No stored pricing or solution catalogue.

As in claude/automata/wdfa.py, the unknowns are the charges of a reachable
reader. Here we first try to certify the simplest fit to a sample *directly*.
The search may use floats. The independent verifier accepts only integers.
"""
from fractions import Fraction
from math import lcm
from pathlib import Path
import sys

from . import priced, scanner
from .rank_search import shapes


def _fit(shape, pairs, stats):
    """Minimize total charges subject to P(y)-P(x) <= 0 on supplied pairs."""
    n = len(shape) // 2
    cache = {}

    def counts(x):
        if x not in cache:
            v = [0] * (3*n)
            s = 0
            for i in range(x.bit_length()):
                row = 2*s + ((x >> i) & 1)
                v[row] += 1
                s = shape[row]
            v[2*n+s] = 1
            cache[x] = v
        return cache[x]

    constraints = set()
    for x, y in pairs:
        before, after = counts(x), counts(y)
        if before == after:
            continue
        # The final-state indicators each sum to 1. Strict componentwise
        # dominance must therefore include a strictly positive edge charge.
        if all(a >= b for a, b in zip(after, before)):
            stats["dominated"] += 1
            return None
        constraints.add(tuple(a-b for a, b in zip(after, before)))
    if not constraints:
        return [1]*(2*n) + [0]*n

    from scipy.optimize import linprog
    stats["sample_lp"] += 1
    fit = linprog([1]*(3*n), A_ub=sorted(constraints), b_ub=[0]*len(constraints),
                  bounds=[(1, None)]*(2*n) + [(0, None)]*n, method="highs")
    if fit.status == 2:
        stats["sample_infeasible"] += 1
        return None
    if not fit.success:
        raise RuntimeError(f"sample fit failed: {fit.message}")
    return fit.x


def _all_length(rows, shape, gap):
    """Existing generic LP as a fallback. No access to its saved certificates."""
    # The original solver uses a sibling import of mach.
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "claude/automata"))
    try:
        from wdfa import solve
    finally:
        sys.path.pop(0)
    return solve(rows, shape, len(shape)//2, gap)


def _proposal(shape, gap, solution):
    fractions = [Fraction(float(p)).limit_denominator(10000) for p in solution]
    scale = lcm(*(p.denominator for p in fractions))
    values = [int(p*scale) for p in fractions]
    k = len(shape)
    return dict(next=list(shape), pay=values[:k], end=values[k:], gap=gap)


def search(rows):
    table = scanner.table(rows)
    paths = [scanner.orbit(table, x, 2) for x in range(512)]
    stats = dict(attempts=0, dominated=0, sample_lp=0, sample_infeasible=0,
                 fallback_lp=0, fallback_no_fit=0, submitted=0,
                 unsupported=0, verified=0)
    for n in range(1, 6):
        for gap in (1, 2):
            pairs = [(x, p[gap]) for x, p in enumerate(paths) if x != p[gap]]
            small = [(x, y) for x, y in pairs if x < 64]
            for shape in shapes(n):
                stats["attempts"] += 1
                if _fit(shape, small, stats) is None:
                    continue
                fit = _fit(shape, pairs, stats)
                if fit is None:
                    continue
                for fallback in (False, True):
                    if fallback:
                        stats["fallback_lp"] += 1
                        fit = _all_length(table, shape, gap)
                        if fit is None:
                            # The fallback does not distinguish numerical and
                            # infeasible outcomes. Neither excludes a proof.
                            stats["fallback_no_fit"] += 1
                            continue
                    args = _proposal(shape, gap, fit)
                    stats["submitted"] += 1
                    try:
                        body = priced.produce(table, args)
                    except ValueError:
                        stats["unsupported"] += 1
                        continue
                    # Any producer/checker disagreement stops the run.
                    priced.check(table, args, body)
                    stats["verified"] += 1
                    claim = dict(format="oel.m14.claim.v1", rows=rows,
                                 method="priced", args=args)
                    return dict(format="oel.m14.evidence.v1", kind="proof",
                                candidate=claim, body=body), stats
    return None, stats
