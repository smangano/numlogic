"""Evaluate the measurement in a typed M12 proposal, never its theorem."""

import operator
from typing import NamedTuple

from .language import SPEC, describe
from .scanner import tick


class ResourceLimit(ValueError):
    """An evaluation or syntax budget was exceeded. This gives no verdict."""

    def __init__(self, resource):
        self.resource = resource
        super().__init__(f"{resource} limit exceeded")


class _Word(NamedTuple):
    # Explicit width preserves high zeros through concatenation and slicing.
    number: int
    width: int


_BINARY = {
    "add": operator.add, "sub": operator.sub, "mul": operator.mul, "max": max,
    "mod": lambda a, b: a % abs(b) if b else 0,
    "eq": operator.eq, "lt": operator.lt, "eqb": operator.eq,
    "xor": operator.xor, "both": operator.and_,
    "and": operator.and_, "or": operator.or_,
}


def _freeze(node):
    """Detach checked program data from subsequent edits to its source lists."""
    result = []
    for token in node:
        result.append(_freeze(token) if type(token) is list else token)
    return tuple(result)


def _prepare(tree, limits):
    budget = SPEC["limits"].copy()
    if limits is not None:
        if type(limits) is not dict or any(
            k not in budget or type(n) is not int or not 0 <= n <= budget[k]
            for k, n in limits.items()
        ):
            raise ValueError("limits must be nonnegative and within the frozen bounds")
        budget.update(limits)
    try:
        cost, _ = describe(tree)
    except ValueError as exc:
        if str(exc) == "program exceeds description budget":
            raise ResourceLimit("cost") from exc
        raise
    if cost > budget["cost"]:
        raise ResourceLimit("cost")
    # main and let wrap a statement whose first argument is the measured
    # expression or predicate. Timing and proof parameters belong to the claim.
    helper = _freeze(tree[1]) if tree[0] == "let" else None
    return _freeze(tree[-1][1]), helper, budget


class _Evaluation:
    def __init__(self, rows, x, helper, budget, trace):
        if type(x) is not int or x < 0:
            raise ValueError("expected a nonnegative input")
        if x.bit_length() > budget["bits"]:
            raise ResourceLimit("bits")
        self.rows, self.x, self.helper, self.budget = rows, x, helper, budget
        self.steps = self.allocation = 0
        self.trace = [] if trace else None

    def _step(self, n=1):
        self.steps += n
        if self.steps > self.budget["steps"]:
            raise ResourceLimit("steps")

    def _charge(self, value):
        if isinstance(value, _Word):
            bits = value.width
        elif type(value) is tuple:  # pair of scalars, each already checked
            bits = sum(max(1, v.bit_length()) for v in value)
        elif type(value) is list:  # vector, charged per cell
            bits = len(value)
        else:
            bits = value.bit_length()
        if type(value) not in (tuple, list) and bits > self.budget["bits"]:
            raise ResourceLimit("bits")
        self.allocation += max(1, bits)
        if self.allocation > self.budget["allocation"]:
            raise ResourceLimit("allocation")
        return value

    def _fold(self, node):
        # No inner register update can open another fold in this grammar.
        self.u, self.v = self.run(node[1])
        if self.trace is not None:
            self.trace.append([self.u, self.v])
        for i in range(self.x.bit_length()):
            self._step()
            self.bit = (self.x >> i) & 1
            self.new = self.run(node[2])
            self.u, self.v = self.new, self.run(node[3])
            if self.trace is not None:
                self.trace.append([self.u, self.v])
        return self.run(node[4])

    def run(self, node):
        self._step()
        op = node[0]
        if op in ("n", "b"):
            value = node[1]
        elif op in _BINARY:
            value = _BINARY[op](self.run(node[1]), self.run(node[2]))
        elif op == "if":
            value = self.run(node[2] if self.run(node[1]) else node[3])
        elif op == "not":
            value = not self.run(node[1])
        elif op == "flip":
            value = 1 - self.run(node[1])
        elif op == "digit":
            value = self.run(node[1])
        elif op == "bit":
            value = self.bit
        elif op == "pair":
            value = (self.run(node[1]), self.run(node[2]))
        elif op == "u":
            value = self.u
        elif op == "v":
            value = self.v
        elif op == "new":
            value = self.new
        elif op == "nil":
            value = []
        elif op == "push":
            if node[1].bit_length() > self.budget["bits"]:
                raise ResourceLimit("bits")
            value = [node[1]] + self.run(node[2])
        elif op == "get":
            vector, i = self.run(node[1]), self.run(node[2])
            value = vector[i] if 0 <= i < len(vector) else 0
        elif op == "fold":
            value = self._fold(node)
        elif op == "param":
            value = self.param
        elif op == "apply":
            # Evaluate nested arguments before entering the helper. Its type
            # disallows calls, so at most one helper invocation can be active.
            self.param = self.run(node[1])
            if self.budget["calls"] < 1:
                raise ResourceLimit("calls")
            value = self.run(self.helper)
        elif op == "input":
            value = _Word(self.x, self.x.bit_length())
        elif op == "at":
            y = self.x
            for _ in range(self.run(node[1])):
                self._step(y.bit_length() + 2)
                y = self._charge(tick(self.rows, y))
            value = _Word(y, y.bit_length())
        elif op == "bits":
            y = abs(self.run(node[1]))
            value = _Word(y, y.bit_length())
        elif op == "num":
            value = self.run(node[1]).number
        elif op == "length":
            value = self.run(node[1]).width
        elif op == "cat":
            low, high = self.run(node[1]), self.run(node[2])
            value = _Word(low.number | (high.number << low.width), low.width + high.width)
        elif op == "cut":
            word = self.run(node[1])
            lo = min(word.width, max(0, self.run(node[2])))
            hi = min(word.width, max(0, self.run(node[3])))
            width = max(0, hi - lo)
            value = _Word((word.number >> lo) & ((1 << width) - 1), width)
        elif op == "map":
            y = 0
            for i in range(self.x.bit_length()):
                self._step()
                self.bit = (self.x >> i) & 1
                y |= self.run(node[1]) << i
            value = _Word(y, self.x.bit_length())
        else:
            raise ValueError("unimplemented expression")
        return self._charge(value)


def evaluate(tree, rows, x, *, trace=False, limits=None):
    """Evaluate one seed and return its value, resource usage and fold trace."""
    node, helper, budget = _prepare(tree, limits)
    vm = _Evaluation(rows, x, helper, budget, trace)
    return {"value": vm.run(node), "steps": vm.steps,
            "allocation": vm.allocation, "trace": vm.trace or []}


def measure(tree, rows):
    """Check once, then evaluate with fresh registers and budgets for each seed."""
    node, helper, budget = _prepare(tree, None)

    def f(x):
        return _Evaluation(rows, x, helper, budget, False).run(node)

    return f
