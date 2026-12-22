"""M12 grammar. Data only, with one optional, nonrecursive unary helper."""

import json
from pathlib import Path

PROTOCOL = Path(__file__).resolve().parents[1] / "protocol"
SPEC = json.loads((PROTOCOL / "initial.json").read_text())
MAX_COST = SPEC["limits"]["cost"]


def grammar():
    """Regular tree grammar. Context types prevent capture during subtree edits."""
    rules = []

    def put(sort, op, *children, cost=1):
        head = (op,) if isinstance(op, str) else op
        rules.append((sort, head, children, cost))

    put("claim", "main", "statement")
    put("claim", "let", "helper", "statement+")
    for i in range(17):
        put("literal", ("n", i), cost=1+i.bit_length())
        put("vector", ("push", i), "vector", cost=1+i.bit_length())
    put("vector", "nil")
    put("helper", "param")
    for suffix in ("", "+"):
        s, n, w, p = (name + suffix for name in ("statement", "int", "word", "pred"))
        # A split proves return below a floor, strict descent above it.
        put(s, "split", n, "literal", "literal", "literal")
        put(s, "return", n, "literal", "literal")
        put(s, "bound", n, "literal", "literal", "literal")
        put(s, "forall", p)
        put(n, "fold", "pair", "update", "second", "finish")
        put(n, "num", w)
        put(n, "length", w)
        put(w, "input")
        put(w, "at", "literal")
        put(w, "map", "digit")
        put(w, "cut", w, n, n)
        put(w, "cat", w, w)
        put(w, "bits", n)
        if suffix:
            put(n, "apply", n)
    put("pair", "pair", "literal", "literal")
    for sort in ("helper", "update", "second", "finish", "int", "int+"):
        flag = {"int": "pred", "int+": "pred+"}.get(sort, sort + "?")
        if sort in ("update", "second", "finish"):
            put(sort, "u")
            put(sort, "v")
        if sort == "second":
            put(sort, "new")
        if sort in ("update", "second"):
            put(sort, "digit", "digit")
            put(flag, "eqb", "digit", "digit")
        for i in range(17):
            put(sort, ("n", i), cost=1+i.bit_length())
        for op in ("add", "sub", "mul", "mod", "max"):
            put(sort, op, sort, sort)
        put(sort, "if", flag, sort, sort)
        put(sort, "get", "vector", sort)
        for op in ("lt", "eq"):
            put(flag, op, sort, sort)
        for op in ("and", "or"):
            put(flag, op, flag, flag)
        put(flag, "not", flag)
    put("digit", "bit")
    for b in range(2):
        put("digit", ("b", b), cost=2)
    put("digit", "flip", "digit")
    for op in ("xor", "both"):
        put("digit", op, "digit", "digit")
    return rules


RULES = grammar()
BY_TYPE = {}
for rule in RULES:
    BY_TYPE.setdefault(rule[0], []).append(rule)


def production(sort, tree):
    if type(tree) is not list or not tree or type(tree[0]) is not str:
        raise ValueError(f"expected a {sort} expression")
    for rule in BY_TYPE[sort]:
        _, head, child, _ = rule
        if (len(tree) == len(head) + len(child) and tree[0] == head[0]
                and (len(head) == 1 or type(tree[1]) is int and tree[1] == head[1])):
            return rule
    raise ValueError(f"invalid constructor in {sort}")


def describe(tree, sort="claim"):
    """Check syntax, types, scope and size. Preorder is a replayable derivation."""
    cost = 0
    steps = []
    stack = [(sort, tree, ())]
    while stack:
        name, node, path = stack.pop()
        _, head, children, points = production(name, node)
        cost += points
        if cost > MAX_COST:
            raise ValueError("program exceeds description budget")
        steps.append((path, name, head, points))
        for i, child in reversed(list(enumerate(children, len(head)))):
            stack.append((child, node[i], path + (i,)))
    return cost, steps


def derive(heads):
    stack = [("claim", [])]
    result = stack[0][1]
    for raw in heads:
        if not stack or type(raw) not in (tuple, list):
            raise ValueError("invalid derivation")
        sort, out = stack.pop()
        rule = next((r for r in BY_TYPE[sort] if r[1] == tuple(raw)), None)
        if rule is None:
            raise ValueError("wrong production for nonterminal")
        out.extend(raw)
        children = [(t, []) for t in rule[2]]
        out.extend(n for _, n in children)
        stack.extend(reversed(children))
    if stack:
        raise ValueError("incomplete derivation")
    describe(result)
    return result
