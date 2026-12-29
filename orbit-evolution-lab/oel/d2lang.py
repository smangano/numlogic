"""D2.1 typed programs. Data only, with finite structural recursion.

Definitions are closed except for their typed parameters and earlier definitions.
A fold can carry any state, including words and nested pairs. Evaluation alone
makes no claim about inputs outside a run. See milestones/D2-language.md.
"""
import operator
import re
from typing import NamedTuple


class ResourceLimit(ValueError):
    """A size or work budget ran out. This is never a refutation."""

    def __init__(self, resource):
        self.resource = resource
        super().__init__(f"{resource} limit exceeded")


class _Function(NamedTuple):
    params: dict
    result: object
    body: list


_LIMITS = {"bits": 4096, "steps": 65536, "allocation": 1 << 20, "trace": 4096}
_ARITY = 8

# Argument sorts, result sort, interpreter. Equality and the polymorphic
# constructors below have their own typing rules.
_PRIMITIVES = {
    "add": (("int", "int"), "int", operator.add),
    "sub": (("int", "int"), "int", operator.sub),
    "mul": (("int", "int"), "int", operator.mul),
    "max": (("int", "int"), "int", max),
    "mod": (("int", "int"), "int", lambda x, m: x % abs(m) if m else 0),
    "lt": (("int", "int"), "bool", operator.lt),
    "le": (("int", "int"), "bool", operator.le),
    "not": (("bool",), "bool", operator.not_),
    "and": (("bool", "bool"), "bool", operator.and_),
    "or": (("bool", "bool"), "bool", operator.or_),
    "xor": (("bool", "bool"), "bool", operator.xor),
    "digit": (("bool",), "int", int),
    "single": (("bool",), "word", lambda b: [b]),
    "length": (("word",), "int", len),
    "at": (("word", "int"), "bool", lambda w, i: 0 <= i < len(w) and w[i]),
    "cat": (("word", "word"), "word", operator.add),
    "slice": (("word", "int", "int"), "word", lambda w, i, j: w[max(i, 0):max(j, 0)]),
}


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def _name(s):
    _require(type(s) is str and re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]{0,31}", s),
             "invalid identifier")
    return s


def _sort(t, depth=0):
    if type(t) is str and t in ("int", "bool", "word"):
        return t
    if depth >= 6:
        raise ResourceLimit("pair depth")
    _require(type(t) is list and len(t) == 3 and t[0] == "pair", "invalid type")
    return ["pair", _sort(t[1], depth + 1), _sort(t[2], depth + 1)]


def _word(bits, limit):
    _require(type(bits) is list, "expected a word")
    if len(bits) > limit:
        raise ResourceLimit("bits")
    _require(all(type(b) is bool for b in bits), "expected a list of booleans")


def _node_budget():
    left = 512

    def charge(depth, units=1):
        nonlocal left
        if depth > 48:
            raise ResourceLimit("expression depth")
        left -= units
        if left < 0:
            raise ResourceLimit("nodes")

    return charge


def _check(program):
    _require(type(program) is dict and program.keys() == {"defs", "body"}
             and type(program["defs"]) is list, "expected defs and body")
    if len(program["defs"]) > 24:
        raise ResourceLimit("definitions")
    functions = {}
    charge = _node_budget()

    def infer(expr, scope, depth=1):
        charge(depth)
        _require(type(expr) is list and expr and type(expr[0]) is str,
                 "expected an expression")
        if len(expr) > _ARITY + 2 or len(expr[0]) > 16:
            raise ValueError("invalid constructor or arity")
        op, *args = expr
        if op == "input":
            _require(not args and scope is None, "input is only available at top level")
            return "word"
        if op in ("int", "bool", "word", "var"):
            _require(len(args) == 1, "expected one literal or name")
            x = args[0]
            if op == "var":
                _name(x)
                _require(scope is not None and x in scope, "unbound variable")
                return scope[x]
            if op == "word":
                _word(x, _LIMITS["bits"])
                charge(depth, len(x))
            elif op == "int":
                _require(type(x) is int, "expected an integer")
                if x.bit_length() > 64:
                    raise ResourceLimit("literal bits")
            else:
                _require(type(x) is bool, "expected a boolean")
            return op
        if op == "call":
            _require(args and _name(args[0]) in functions, "unknown function")
            fn = functions[args[0]]
            actual = [infer(arg, scope, depth + 1) for arg in args[1:]]
            _require(actual == list(fn.params.values()), "call argument mismatch")
            return fn.result
        if op in ("fold", "repeat"):
            _require(len(args) == 3 and _name(args[2]) in functions,
                     "expected a sequence or bound, a seed and an earlier function")
            fn = functions[args[2]]
            source, item = ("word", "bool") if op == "fold" else ("int", "int")
            _require(infer(args[0], scope, depth + 1) == source, "wrong iteration source")
            state = infer(args[1], scope, depth + 1)
            _require(list(fn.params.values()) == [state, item] and fn.result == state,
                     "iteration step must preserve the state type")
            return state

        types = tuple(infer(arg, scope, depth + 1) for arg in args)
        if op == "pair" and len(types) == 2:
            return _sort(["pair", *types])
        if op in ("fst", "snd") and len(types) == 1 and type(types[0]) is list:
            return types[0][1 if op == "fst" else 2]
        if op == "eq" and len(types) == 2 and types[0] == types[1]:
            return "bool"
        if op == "if" and len(types) == 3 and types[0] == "bool" and types[1] == types[2]:
            return types[1]
        if op in _PRIMITIVES and types == _PRIMITIVES[op][0]:
            return _PRIMITIVES[op][1]
        raise ValueError(f"invalid operator, arguments or types for {op}")

    for spec in program["defs"]:
        _require(type(spec) is dict and spec.keys() == {"name", "params", "body"},
                 "invalid definition")
        name = _name(spec["name"])
        _require(name not in functions, "duplicate function")
        params = spec["params"]
        _require(type(params) is list and len(params) <= _ARITY, "invalid parameters")
        charge(0, 1 + len(params))
        scope = {}
        for param in params:
            _require(type(param) is list and len(param) == 2, "expected name and type")
            key = _name(param[0])
            _require(key not in scope, "duplicate parameter")
            scope[key] = _sort(param[1])
        # Insert only after checking the entire body, even its unselected branches.
        functions[name] = _Function(scope, infer(spec["body"], scope), spec["body"])
    return functions, infer(program["body"], None)


def validate(program):
    """Check every definition and the entry expression. Return the result sort."""
    return _check(program)[1]


def inline(program, name):
    """Expand ordinary calls in a named body. Iteration names stay explicit.

    Delayed substitutions carry the *caller's* bindings. Charge each copy before
    building it. Even a small acyclic program can have an exponential expansion.
    """
    functions, _ = _check(program)
    _require(_name(name) in functions, "unknown function")
    charge = _node_budget()

    def visit(expr, bindings, depth):
        charge(depth)
        op = expr[0]
        if op == "call":
            fn = functions[expr[1]]
            actual = {p: (arg, bindings) for p, arg in zip(fn.params, expr[2:])}
            return visit(fn.body, actual, depth + 1)
        if op == "var" and expr[1] in bindings:
            arg, outer = bindings[expr[1]]
            return visit(arg, outer, depth + 1)
        if op == "word":
            charge(depth, len(expr[1]))
            return [op, expr[1][:]]
        return [visit(x, bindings, depth + 1) if type(x) is list else x for x in expr]

    return visit(functions[name].body, {}, 1)


def evaluate(program, bits, *, trace=None, limits=None):
    """Evaluate on an explicit low-first list of booleans. Append steps on success."""
    functions, _ = _check(program)
    budget = _LIMITS.copy()
    if limits is not None:
        _require(type(limits) is dict and all(k in budget and type(v) is int
                 and 0 <= v <= budget[k] for k, v in limits.items()), "invalid limits")
        budget.update(limits)
    _word(bits, budget["bits"])
    _require(trace is None or type(trace) is list, "expected a trace list")
    events = []

    def account(value):
        if type(value) is tuple:
            for item in value:
                account(item)
            return
        size = len(value) if type(value) is list else value.bit_length()
        if size > budget["bits"]:
            raise ResourceLimit("bits")
        budget["allocation"] -= max(size, 1)
        if budget["allocation"] < 0:
            raise ResourceLimit("allocation")

    def call(name, args, depth):
        fn = functions[name]
        return run(fn.body, dict(zip(fn.params, args)), depth + 1)

    def run(expr, env, depth):
        if depth > 128:
            raise ResourceLimit("evaluation depth")
        budget["steps"] -= 1
        if budget["steps"] < 0:
            raise ResourceLimit("steps")
        op = expr[0]
        if op in ("int", "bool", "word"):
            value = expr[1]
        elif op == "var":
            value = env[expr[1]]
        elif op == "input":
            value = bits
        elif op == "if":
            branch = 2 if run(expr[1], env, depth + 1) else 3
            value = run(expr[branch], env, depth + 1)
        elif op in ("fold", "repeat"):
            source = run(expr[1], env, depth + 1)
            value = run(expr[2], env, depth + 1)
            name = expr[3]
            if op == "repeat":
                if source > budget["steps"]:
                    raise ResourceLimit("steps")
                source = range(max(0, source))
            for i, item in enumerate(source):
                before = value
                value = call(name, (before, item), depth)
                if trace is not None:
                    if len(events) >= budget["trace"]:
                        raise ResourceLimit("trace")
                    events.append(dict(op=op, name=name, index=i, before=before,
                                       arg=item, after=value))
        elif op == "call":
            value = call(expr[1], [run(x, env, depth + 1) for x in expr[2:]], depth)
        else:
            args = [run(x, env, depth + 1) for x in expr[1:]]
            if op == "pair":
                value = tuple(args)
            elif op in ("fst", "snd"):
                value = args[0][0 if op == "fst" else 1]
            elif op == "eq":
                value = args[0] == args[1]
            else:
                value = _PRIMITIVES[op][2](*args)
        account(value)
        return value

    def export(value):
        if type(value) is tuple:
            return [export(item) for item in value]
        if type(value) is list:
            return value[:]
        return value

    result = export(run(program["body"], {}, 1))
    if trace is not None:
        trace.extend({**event, "before": export(event["before"]), "after": export(event["after"])}
                     for event in events)
    return result
