"""One syntactic deletion trial on an already checked D2.18 proof program.

This module only constructs the candidate. The caller must independently
recompile and replay it against the same host task and the same premise.
A failed trial says nothing about other ways to prove the result.
"""

import ast
from copy import deepcopy


# Positions in an operation that contain nested blocks. A short have omits
# its body. Strong induction has only a step, at the same offset as induct.
_CHILDREN = {"have": (3,), "split": (3, 4), "cases": (3, 4),
             "induct": (4, 5), "strong": (5,)}
_RULES = {"rw", "rw_at", "simp", "simp_at", "unfold", "unfold_at"}
_PLAIN = {"omega", "rfl", "constructor", "assumption", "symm", "left", "right",
          "decide", "intro"}


def _mentions(expr, missing):
    """D2.18 parses dotted facts such as Eq.refl as one fixed name."""
    def visit(node):
        if isinstance(node, ast.Attribute):
            return False
        if isinstance(node, ast.Name):
            return node.id in missing
        # The checked grammar forbids shadowing any in-scope name. Lambda
        # parameters are ast.arg, so only occurrences in their body count.
        return any(visit(child) for child in ast.iter_child_nodes(node))

    return visit(ast.parse(expr, mode="eval").body)


def _children(step):
    return (i for i in _CHILDREN.get(step[0], ()) if i < len(step))


def _size(step):
    return 1 + sum(_size(child) for i in _children(step) for child in step[i])


def _prune(step, missing):
    """Return the surviving operation or None. Keep independent rewrite rules."""
    op = step[0]
    if op in _PLAIN:
        return step
    if op in _RULES:
        start = 2 if op.endswith("_at") else 1
        if start == 2 and step[1] in missing:
            return None
        rules = [r for r in step[start:] if not _mentions(r, missing)]
        return step[:start] + rules if rules else None
    if op in ("have", "obtain", "cases"):
        expr = step[2]
    elif op in ("exact", "apply", "change", "split", "induct", "strong"):
        expr = step[1]
    else:
        raise ValueError("unsupported operation in deletion trial")
    return None if _mentions(expr, missing) else step


def _block(steps, inherited):
    missing = inherited.copy()
    kept = []
    removed = 0
    for original in steps:
        step = _prune(original, missing)
        if step is None:
            removed += _size(original)
            if original[0] == "have":
                missing.add(original[1])
            elif original[0] == "obtain":
                missing.update(original[1])
            continue
        # A generator may have shared one operation between distinct scopes.
        step = list(step)
        for i in _children(step):
            body, count = _block(step[i], missing)
            removed += count
            if not body and step[0] == "have":
                # No proof left for this local binding. Erase downstream
                # references in this block, leaving sibling scopes intact.
                missing.add(step[1])
                removed += 1
                break
            step[i] = body or [["assumption"]]
        else:
            kept.append(step)
    return kept, removed


def cut(proposal, name):
    """Return a fresh proof program and number of operations removed elsewhere.

    Delete exactly one lemma. Keep the task, solver plan, definitions, declared
    statements and open premises fixed. If a reference in one of those would
    prevent deletion, raise ValueError. Remove steps using the missing name and
    cascade through lost local bindings. For a mandatory proof block that
    becomes empty, try only Lean's assumption. Count whole dropped subtrees,
    excluding the deleted lemma's own proof and any partial rule-list edits.
    """
    if type(proposal) is not dict or proposal.get("kind") != "proof" or type(name) is not str:
        raise ValueError("expected a checked proof and a lemma name")
    indices = [i for i, d in enumerate(proposal["lemmas"]) if d["name"] == name]
    if len(indices) != 1:
        raise ValueError("expected exactly one matching lemma")
    index, = indices
    missing = {name}
    if "assuming" in proposal and _mentions(proposal["assuming"], missing):
        raise ValueError("cannot change the open premise")

    result = deepcopy(proposal)
    del result["lemmas"][index]
    removed = 0
    # No forward references. Earlier declarations may have used the same
    # spelling for a local binder before the selected lemma came into scope.
    for decl in result["lemmas"][index:] + [result]:
        if decl is not result:
            types = [decl["type"], *(ty for _, ty in decl["params"])]
            if any(_mentions(ty, missing) for ty in types):
                raise ValueError("cannot change a retained declaration's signature")
        body, count = _block(decl["proof"], missing)
        decl["proof"] = body or [["assumption"]]
        removed += count
    return result, removed
