"""Reuse the eight-input calibration panel as a D2.1 proposal source."""

import operator

from . import d2lang
from .counts import enumerate_small
from .d2proof import bits, tick, validate_table
from .language import RULES

OPS = (operator.lt, operator.le, operator.eq, operator.ne, operator.ge, operator.gt)


def _translate(expr):
    """All M12 update productions reachable through cost four, with v fixed at 0."""
    op, *args = expr
    if op == "u":
        return ["var", "u"]
    if op == "v":
        return ["int", 0]
    if op == "n":
        return ["int", args[0]]
    if op == "bit":
        return ["var", "b"]
    if op == "b":
        return ["bool", bool(args[0])]
    if op == "get" and args[0] in (["nil"], ["push", 0, ["nil"]]):
        return ["int", 0]  # Every possible index gives zero.
    return [{"flip": "not", "both": "and"}.get(op, op), *map(_translate, args)]


def candidates():
    for cost in range(1, 5):
        for expr in enumerate_small(RULES, "update", cost):
            yield {"defs": [{"name": "advance", "params": [["u", "int"], ["b", "bool"]],
                             "body": _translate(expr)}],
                   "body": ["fold", ["input"], ["int", 0], "advance"]}


def screen(rows, start=0):
    validate_table(rows, start)
    panel = range(8)
    nxt = [tick(rows, start, x) for x in panel]
    attempts = boundary = 0
    hits = []
    for program in candidates():
        v = {x: d2lang.evaluate(program, bits(x)) for x in set(panel).union(nxt)}
        for op in OPS:
            attempts += 1
            if not all(op(v[x], x.bit_length()) for x in panel):
                continue
            if any(op(v[x], 0) for x in panel if x):
                continue
            boundary += 1
            if all(not op(v[x], t) or op(v[nxt[x]], t-1)
                   for x in panel for t in range(1, 4)):
                hits.append({"op": op.__name__, "program": program})
    return {"attempts": attempts, "boundary": boundary, "hits": hits}
