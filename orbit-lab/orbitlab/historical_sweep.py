"""Deadline checks for the fixed historical grammar and validated Rule.expr trees.

Only a yes/no answer is needed to screen a seed. A starting width of at
most 12 gains at most 3 * 7 bits per tick (three levels of arithmetic,
each with shifts bounded by seven). Even at tick 64 this is within the
M02 bit budget. Witnesses and longer histories use the ordinary analyzer.
"""

from functools import lru_cache
from typing import Callable, Iterable, Iterator, Optional

from .rules import Expr, _OPS


@lru_cache(maxsize=4096)
def _step(expr: Expr) -> Callable[[int], int]:
    """Bind operators once. Keep parity lazy and never execute rule text."""
    if expr == "x":
        return lambda x: x
    if isinstance(expr, int):
        return lambda x: expr
    op, a, b = expr
    if op == "parity":
        left, right = _step(a), _step(b)
        return lambda x: left(x) if x & 1 else right(x)
    apply = _OPS[op]
    # Avoid a call per leaf on shifts and the common x op x edits.
    if isinstance(b, int):
        if a == "x":
            return lambda x: apply(x, b)
        left = _step(a)
        return lambda x: apply(left(x), b)
    if a == b == "x":
        return lambda x: apply(x, x)
    left, right = _step(a), _step(b)
    return lambda x: apply(left(x), right(x))


def misses(expr: Expr, seeds: Iterable[int], deadline: int = 32) -> Iterator[int]:
    """Yield seeds with no strict descent by the deadline, in input order."""
    step = _step(expr)
    ticks = range(deadline)
    for seed in seeds:
        value = seed
        for _ in ticks:
            value = step(value)
            if value < seed:
                break
        else:
            yield seed


@lru_cache(maxsize=4096)
def first_miss(expr: Expr, start: int, stop: int, deadline: int = 32) -> Optional[int]:
    """Stop at the earliest miss in [start, stop). Cache repeated proposals."""
    return next(misses(expr, range(start, stop), deadline), None)
