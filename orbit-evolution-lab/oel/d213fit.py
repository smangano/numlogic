"""Fit M14 integer prices for one supplied reader and one or two ticks.

Only the charges are unknown. A negative answer is scoped to this shape,
stride and coefficient box, and relies on Z3 unless a sample rules it out.
Every positive answer passes the original all-input checks.
"""
from functools import lru_cache
import re

from . import priced, scanner
from .d24check import _z3


class _Term(str):
    """SMT arithmetic needed by priced._edges and priced._finish."""

    def __neg__(self):
        return _Term(f"(- {self})")

    def __add__(self, other):
        return _Term(f"(+ {self} {other})")

    __radd__ = __add__

    def __sub__(self, other):
        return _Term(f"(- {self} {other})")


@lru_cache(maxsize=16)
def _gains(table, gap):
    return tuple((x, y) for x in range(64)
                 if (y := scanner.orbit(table, x, gap)[-1]).bit_length() > x.bit_length())


def _dominated(shape, x, y):
    """M14 screen. A longer output using every input edge at least as
    often and ending in the same state strictly increases every price.
    """
    delta = [0] * len(shape)
    ends = []
    for word, sign in ((x, -1), (y, 1)):
        state = 0
        while word:
            edge = 2 * state + (word & 1)
            delta[edge] += sign
            state = shape[edge]
            word >>= 1
        ends.append(state)
    return ends[0] == ends[1] and min(delta) >= 0


def _constraints(table, args, names, *, rational=False):
    roots, edges, ends, nodes = priced._graph(table, args)
    # Signed prefix potentials need no box. Existence suffices here.
    # The checker will reconstruct tight, attained bounds from the prices.
    potential = {u: f"h{i}" for i, u in enumerate(nodes)}
    sort = "Real" if rational else "Int"
    yield "(set-logic QF_LRA)" if rational else "(set-logic QF_LIA)"
    for name in [*names, *potential.values()]:
        yield f"(declare-const {name} {sort})"
    for i, name in enumerate(names):
        lo = 1 if i < len(args["pay"]) else 0
        high = "" if rational else " 8"
        yield f"(assert (<= {lo} {name}{high}))"
    for u, c in roots.items():
        yield f"(assert (= {potential[u]} {c}))"
    for u, v, w in edges:
        yield f"(assert (<= (+ {potential[u]} {w}) {potential[v]}))"
    for u, c in ends.items():
        yield f"(assert (<= (+ {potential[u]} {c}) 0))"


def fit(rows, shape, gap):
    """Minimize total charges, then pay and end in order. Return None on infeasibility."""
    table = scanner.table(rows)
    if type(shape) is not tuple or not 2 <= len(shape) <= 16 or len(shape) % 2:
        raise ValueError("expected two transitions per state for one to eight states")
    k = len(shape)
    args = dict(next=list(shape), pay=[1]*k, end=[0]*(k//2), gap=gap)
    priced.validate(args, max_states=8)
    if any(_dominated(shape, x, y) for x, y in _gains(table, gap)):
        return None

    names = [_Term(f"c{i}") for i in range(k + k//2)]
    symbolic = dict(args, pay=names[:k], end=names[k:])
    query = "\n".join(_constraints(table, symbolic, names)) + "\n"
    # Check feasibility first so unsat never triggers a get-value error.
    if _z3(query + "(check-sat)\n") == "unsat":
        return None
    fields = " ".join(names)
    query += f"(set-option :opt.priority lex)\n(minimize (+ {fields}))\n"
    query += "".join(f"(minimize {name})\n" for name in names)
    output = _z3(query + f"(check-sat)\n(get-value ({fields}))\n")
    pattern = "".join(rf"\({name}\s+([0-8])\)\s*" for name in names)
    model = re.fullmatch(r"sat\s+\(\s*" + pattern + r"\)", output)
    if not model:
        raise RuntimeError("invalid or incomplete Z3 price assignment")
    charges = list(map(int, model.groups()))
    args.update(pay=charges[:k], end=charges[k:])
    body = priced.produce(table, args, max_states=8)
    priced.check(table, args, body, max_states=8)
    return args
