"""One-token edits on the original, ordered rule trees."""

import hashlib

from .reports import exact_json
from .rules import Rule

BINARY_OPS = ("add", "and", "or", "xor")
SHIFTS = ("shl", "shr")


def _cost(expr):
    if isinstance(expr, int):
        return 0, 1, max(1, expr.bit_length())
    if expr == "x":
        return 0, 0, 0
    _, left, right = expr
    a, b, c = _cost(left)
    d, e, f = _cost(right)
    return 1 + a + d, b + e, c + f


def rule_cost(rule: Rule) -> dict:
    """Charge repeated operations and literals, including shift counts, in place."""
    operations, literals, bits = _cost(rule.expr)
    return {"operations": operations, "literals": literals, "literal_bits": bits}


def _identity(kind, data):
    # IDs describe structure, excluding display names, outcomes and random seeds.
    payload = exact_json(data, compact=True).encode("ascii")
    return kind + ".v1:" + hashlib.sha256(payload).hexdigest()


def _difference(a, b):
    """Follow the only changed branch, then classify the differing token."""
    path = []
    shift_amount = False
    while isinstance(a, list) and isinstance(b, list):
        changed = [i for i in range(3) if a[i] != b[i]]
        if len(changed) != 1:
            break
        i = changed[0]
        path.append(i)
        if i == 0:
            if a[0] in BINARY_OPS and b[0] in BINARY_OPS:
                return "operator", path, a, b
            if a[0] in SHIFTS and b[0] in SHIFTS:
                return "shift_direction", path, a, b
            break
        shift_amount = i == 2 and a[0] in SHIFTS
        a, b = a[i], b[i]
    if isinstance(a, int) and isinstance(b, int) and abs(a - b) == 1:
        return ("shift_amount" if shift_amount else "literal"), path, a, b
    raise ValueError("rules must differ by exactly one allowed operator, shift or unit literal edit")


def _replace(expr, path, value):
    if not path:
        return value
    i = path[0]
    if type(i) is not int or i not in (0, 1, 2) or not isinstance(expr, list):
        raise ValueError("invalid edit path")
    result = expr.copy()
    result[i] = _replace(expr[i], path[1:], value)
    return result


def _edit(a, b):
    kind, path, old, new = _difference(a, b)
    # An operator is at index zero of its subtree. A literal is a leaf.
    operator = kind in ("operator", "shift_direction")
    return {"kind": kind, "path": path, "before": old[0] if operator else old,
            "after": new[0] if operator else new, "old_subtree": old, "new_subtree": new}


def describe_pair(parent: Rule, child: Rule) -> dict:
    """Record direction and a replayable edit separately from the unordered ID."""
    a, b = parent.to_dict(), child.to_dict()
    edit = _edit(a["expr"], b["expr"])
    ids = [_identity("rule", rule["expr"]) for rule in (a, b)]
    # Neighbors at the same edit site share this context, in either direction.
    context = _replace(a["expr"], edit["path"], None)
    return {
        "format": "orbit-lab.pair.v1",
        "pair_id": _identity("pair", sorted(ids)),
        "family_id": _identity("family", [edit["kind"], context]),
        "parent": a, "child": b, "edit": edit,
        "costs": {"parent": rule_cost(parent), "child": rule_cost(child)},
    }


def _matches(expected, given):
    """Compare edit evidence without accepting True or 1.0 in place of 1."""
    if type(expected) is not type(given):
        return False
    if isinstance(expected, dict):
        return expected.keys() == given.keys() and all(_matches(v, given[k]) for k, v in expected.items())
    if isinstance(expected, list):
        return len(expected) == len(given) and all(_matches(a, b) for a, b in zip(expected, given))
    return expected == given


def replay_edit(parent: Rule, edit: dict, child_name: str) -> Rule:
    """Rebuild a child from its parent and the recorded edit alone."""
    if not isinstance(edit, dict) or not isinstance(edit.get("path"), list) or "after" not in edit:
        raise ValueError("expected an edit record")
    expr = parent.to_dict()["expr"]
    updated = _replace(expr, edit["path"], edit["after"])
    child = Rule(child_name, updated)
    if not _matches(_edit(expr, updated), edit):
        raise ValueError("edit does not match the supplied parent and replacement")
    return child
