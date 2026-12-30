"""Content identities and capture-free reuse for checked D2.1 definitions."""
from copy import deepcopy
import hashlib
import json

from . import d2lang


def _rewrite(expr, functions=None, params=None):
    """Return a rewritten expression and its direct function references in order."""
    refs = {}

    def ref(name):
        refs[name] = None
        return name if functions is None else functions[name]

    def visit(node):
        op, *args = node
        if op == "call":
            return [op, ref(args[0]), *map(visit, args[1:])]
        if op in ("fold", "repeat"):
            return [op, visit(args[0]), visit(args[1]), ref(args[2])]
        if op == "var":
            return [op, args[0] if params is None else params[args[0]]]
        if op in ("word", "int", "bool"):
            return deepcopy(node)
        return [op, *map(visit, args)]

    return visit(expr), list(refs)


def _closure(functions, roots):
    # D2.1 checks definitions in topological order. Track *names* here so a
    # duplicate definition does not inherit reachability from an equivalent one.
    used = set(roots)
    for name in reversed(functions):
        if name in used:
            used.update(_rewrite(functions[name].body)[1])
    return used


def analyze(program):
    """Index every definition, including unused ones, in declaration order.

    IDs ignore the spelling of function and parameter names. They retain
    argument order, types, syntax and the content of referenced definitions.
    'used' is structural reachability from the root, including both branches
    of a conditional. It does not imply runtime use or mathematical necessity.
    """
    functions, _ = d2lang._check(program)
    used = _closure(functions, _rewrite(program["body"])[1])
    ids = {}
    records = []
    for spec in program["defs"]:
        name = spec["name"]
        fn = functions[name]
        body, refs = _rewrite(fn.body, ids, {arg: i for i, arg in enumerate(fn.params)})
        key = ["oel.d2.helper.v1", list(fn.params.values()), fn.result, body]
        data = json.dumps(key, separators=(",", ":")).encode("ascii")
        ids[name] = hashlib.sha256(data).hexdigest()
        records.append({
            "name": name,
            "id": ids[name],
            "dependencies": list(dict.fromkeys(ids[ref] for ref in refs)),
            "used": name in used,
            "definition": deepcopy(spec),
            "result": deepcopy(fn.result),
        })
    return records


def reuse(program, name, target, alias):
    """Prepend a named helper and its dependencies to a fresh target program.

    The target may reference the requested alias. No other missing references
    may be satisfied incidentally. Conflicting private names are freshened.
    """
    functions, _ = d2lang._check(program)
    if d2lang._name(name) not in functions:
        raise ValueError("unknown function")
    d2lang._name(alias)
    if (type(target) is not dict or target.keys() != {"defs", "body"}
            or type(target["defs"]) is not list):
        raise ValueError("expected defs and body")
    reserved = {alias}
    for spec in target["defs"]:
        if type(spec) is not dict:
            raise ValueError("invalid definition")
        key = d2lang._name(spec.get("name"))
        if key == alias:
            raise ValueError("alias already defined")
        reserved.add(key)

    needed = _closure(functions, [name])
    renames = {name: alias}
    additions = []
    for spec in program["defs"]:
        key = spec["name"]
        if key not in needed:
            continue
        if key != name:
            fresh = key
            i = 0
            while fresh in reserved:
                i += 1
                suffix = f"_{i}"
                fresh = key[:32 - len(suffix)] + suffix
            reserved.add(fresh)
            renames[key] = fresh
        body, _ = _rewrite(spec["body"], renames)
        additions.append(dict(name=renames[key], params=spec["params"], body=body))

    combined = {"defs": additions + target["defs"], "body": target["body"]}
    d2lang.validate(combined)
    private = set(renames.values()) - {alias}
    for node in [target, *target["defs"]]:
        if private.intersection(_rewrite(node["body"])[1]):
            raise ValueError("target references a private dependency")
    return deepcopy(combined)
