"""Compatibility sampler for feedback_target_baselines.py at 839ca97.

This grammar uses one Random instance for everything, including the edit
choice *after* a successful parent test. Keep it out of the indexed generator.
"""

from collections import Counter
from random import Random

from .historical_sweep import first_miss
from .pairs import BINARY_OPS, SHIFTS
from .rules import Rule


SEED = 1219
SMALL, LARGE, DEADLINE = 256, 4096, 32
SPECIAL = sorted({v for k in range(8, 12) for v in (
    1 << k, (1 << k) + 1, (2 << k) - 1, (2 << k) - 2, 3 << (k - 1),
    int("10" * ((k + 1) // 2) + "1" * ((k + 1) % 2), 2),
    int("1" + "01" * (k // 2) + "0" * (k % 2), 2))})


def _grow(rng, depth):
    if depth == 0 or rng.random() < 0.3:
        return "x" if rng.random() < 0.6 else rng.randint(1, 7)
    if rng.random() < 0.4:
        return rng.choice(("shr", "shl")), _grow(rng, depth - 1), rng.randint(1, 7)
    return rng.choice(BINARY_OPS), _grow(rng, depth - 1), _grow(rng, depth - 1)


def _parent(rng):
    if rng.random() < 0.3:
        return "parity", _grow(rng, 3), _grow(rng, 3)
    return _grow(rng, 3)


def _edits(expr):
    """The neighbor *order* matters. A shift edits its amount before its input."""
    if expr == "x":
        return
    if isinstance(expr, int):
        yield from (n for n in (expr - 1, expr + 1) if 1 <= n <= 7)
        return
    op, left, right = expr
    if op in SHIFTS:
        yield ("shr" if op == "shl" else "shl"), left, right
        for amount in _edits(right):
            yield op, left, amount
    elif op in BINARY_OPS:
        for other in BINARY_OPS:
            if op != other:
                yield other, left, right
    for child in _edits(left):
        yield op, child, right
    if op not in SHIFTS:
        for child in _edits(right):
            yield op, left, child


class HistoricalSample:
    """Yield first occurrences in parent-to-child order, with one-based positions."""

    def __init__(self):
        self.rng = Random(SEED)
        self.rejections = Counter()

    def pairs(self, count):
        seen = set()
        for attempt in range(1, 40 * 20000 + 1):
            a = Rule("Parent", _parent(self.rng)).expr
            if first_miss(a, 2, SMALL, DEADLINE) is not None:
                self.rejections["parent"] += 1
                continue
            choices = list(_edits(a))
            if not choices:
                self.rejections["no_edit"] += 1
                continue
            b = Rule("Child", self.rng.choice(choices)).expr
            if a == b or first_miss(b, 2, SMALL, DEADLINE) is not None:
                self.rejections["child"] += 1
                continue
            key = frozenset((a, b))
            if key in seen:
                self.rejections["duplicate"] += 1
                continue
            seen.add(key)
            yield len(seen), attempt, a, b
            if len(seen) == count:
                return
        raise ValueError(f"historical sampler exhausted after {len(seen)} eligible pairs")

    def probes(self):
        # These draws belong to the *end* of the requested population.
        return {"small": self.rng.sample(range(2, SMALL), 64),
                "probe": self.rng.sample(range(SMALL, LARGE), 64), "special": SPECIAL}
