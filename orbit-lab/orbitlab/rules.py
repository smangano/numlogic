"""Validated arithmetic trees. A rule is data and never evaluated as source."""

import json
import operator
from dataclasses import dataclass
from decimal import Decimal
from typing import Iterator, Optional, Union

RULE_FORMAT = "orbit-lab.rule.v1"
MAX_DEPTH = 128  # Number of operations on a root-to-leaf path.
MAX_SHIFT = 65_536
_OPS = {
    "add": operator.add,
    "and": operator.and_,
    "or": operator.or_,
    "xor": operator.xor,
    "shl": operator.lshift,
    "shr": operator.rshift,
}
# A validated expression contains only natural numbers, "x" and immutable triples.
Expr = Union[int, str, tuple[str, "Expr", "Expr"]]


def _natural(value, path):
    if type(value) is not int or value < 0:  # JSON booleans are not literals.
        raise ValueError(f"{path} must be a nonnegative integer")
    return value


def _validate(node, path="expr", depth=0) -> Expr:
    if node == "x":
        return "x"
    if type(node) is int:
        return _natural(node, path)
    if not isinstance(node, (list, tuple)) or len(node) != 3:
        raise ValueError(f'{path} must be "x", a nonnegative integer or [op, left, right]')
    if depth >= MAX_DEPTH:
        raise ValueError(f"expression exceeds the maximum depth of {MAX_DEPTH} operations")
    op, left, right = node
    if not isinstance(op, str) or (op not in _OPS and op != "parity"):
        raise ValueError(f"{path}: unknown operation {op!r}")
    if op in ("shl", "shr"):
        if _natural(right, f"{path}[2] shift amount") > MAX_SHIFT:
            raise ValueError(f"{path}[2] shift amount must be at most {MAX_SHIFT}")
    return (op, _validate(left, f"{path}[1]", depth + 1),
            _validate(right, f"{path}[2]", depth + 1))


def _tree(expr: Expr):
    if isinstance(expr, tuple):
        op, left, right = expr
        return [op, _tree(left), _tree(right)]
    return expr


def _evaluate(expr: Expr, x: int) -> int:
    if isinstance(expr, int):
        return expr
    if expr == "x":
        return x
    op, left, right = expr
    if op == "parity":
        return _evaluate(left if x & 1 else right, x)
    return _OPS[op](_evaluate(left, x), _evaluate(right, x))


def _literal(digits):
    if digits.startswith("-"):
        raise ValueError("rule integers must be unsigned, including zero")
    return int(Decimal(digits))


def _unique_fields(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"duplicate rule field: {key!r}")
        obj[key] = value
    return obj


@dataclass(frozen=True, init=False)
class Rule:
    """An immutable rule with the original operand order and edit sites intact."""

    name: str
    expr: Expr

    def __init__(self, name: str, expr):
        if not isinstance(name, str) or not name.strip():
            raise ValueError("name must be a nonempty string")
        object.__setattr__(self, "name", name)
        object.__setattr__(self, "expr", _validate(expr))

    @classmethod
    def from_json(cls, text: str) -> "Rule":
        try:
            doc = json.loads(text, object_pairs_hook=_unique_fields, parse_int=_literal)
        except RecursionError as exc:
            # The JSON decoder can reach its own limit before validation starts.
            raise ValueError(f"JSON nested too deeply (maximum expression depth {MAX_DEPTH})") from exc
        if not isinstance(doc, dict) or doc.keys() != {"format", "name", "expr"}:
            raise ValueError("expected a rule object with exactly format, name and expr")
        if doc["format"] != RULE_FORMAT:
            raise ValueError(f"expected rule format {RULE_FORMAT}")
        return cls(doc["name"], doc["expr"])

    def to_dict(self) -> dict:
        """Return a fresh JSON-compatible copy without simplifying the tree."""
        return {"format": RULE_FORMAT, "name": self.name, "expr": _tree(self.expr)}

    def step(self, x: int) -> int:
        return _evaluate(self.expr, _natural(x, "state"))

    def iter_trace(self, seed: int, steps: int, *, max_bits: Optional[int] = None) -> Iterator[int]:
        """Yield exact states, checking an optional width limit before each yield."""
        state = _natural(seed, "seed")
        _natural(steps, "steps")
        if max_bits is not None and (type(max_bits) is not int or max_bits < 1):
            raise ValueError("max_bits must be a positive integer")
        for tick in range(steps + 1):
            if tick:
                state = self.step(state)
            if max_bits is not None and state.bit_length() > max_bits:
                raise ValueError(f"state at tick {tick} exceeds the {max_bits}-bit limit")
            yield state

    def trace(self, seed: int, steps: int, *, max_bits: Optional[int] = None) -> list[int]:
        """Include tick zero, then exactly steps updates, even after repeats."""
        return list(self.iter_trace(seed, steps, max_bits=max_bits))
