"""Reconstruct accepted histories using Python, independent of the native worker."""

from dataclasses import asdict

import beam  # Set up the shared direct construction and oel imports.
from direct import CUTS, LIMIT, STATES
from oel.grouping_graph import admits
from oel.grouping_product import certify, product
from oel.grouping_reader import Joint, Moore, normalize
from oel.grouping_search import digest, observation


def _raw(joint, root, rows):
    labels = tuple(-1 if v is None else v for v in joint.label)
    return Moore(root, tuple(map(tuple, rows)), labels)


def apply(code, joint: Joint, ops) -> Joint:
    """Update raw indices in place and renumber only after all operations."""
    if not isinstance(ops, list) or not 1 <= len(ops) <= 3:
        raise ValueError("expected one to three edits")
    root = joint.root
    rows = [list(pair) for pair in joint.step]
    for op in ops:
        if not isinstance(op, list) or len(op) != 3 or any(type(k) is not int for k in op):
            raise ValueError("bad edit")
        u, b, v = op
        if not (0 <= u < len(rows) and 0 <= v < len(rows) and 0 <= b <= 2):
            raise ValueError("invalid state or wire")
        if b == 2:
            if u == v:
                raise ValueError("self merge")
            if root == u:
                root = v
            for pair in rows:
                for bit in (0, 1):
                    if pair[bit] == u:
                        pair[bit] = v
        else:
            if len(ops) == 1 and rows[u][b] == v:
                raise ValueError("unchanged wire")
            rows[u][b] = v
    try:
        return normalize(observation(code), _raw(joint, root, rows), limit=LIMIT)
    except OverflowError as exc:
        raise ValueError("normalization limit") from exc


def _validate(code, word, joint):
    if joint.states > STATES:
        raise ValueError("reader exceeds memory limit")
    try:
        graph = product(code, joint, limit=LIMIT)
        certify(code, joint, graph.witnesses, limit=CUTS)
    except OverflowError as exc:
        raise ValueError("product or coverage limit") from exc
    if admits(joint.moves, graph.edges, word):
        raise ValueError("target still admitted")


def replay(code, word, start: Joint, log: dict) -> Joint:
    """Check each selected reader, returning the earliest smallest success."""
    if not isinstance(log, dict) or not isinstance(log.get("rounds"), list):
        raise ValueError("missing rounds")
    _validate(code, word, start)
    current = best = start
    for i, row in enumerate(log["rounds"], 1):
        if not isinstance(row, dict) or not {
                "parent", "ops", "child", "size", "restart", "kind"} <= row.keys():
            raise ValueError(f"round {i}: missing fields")
        if row["kind"] not in ("greedy", "walk") or type(row["restart"]) is not bool:
            raise ValueError(f"round {i}: invalid policy or restart")
        if row["parent"] != digest(asdict(current)):
            raise ValueError(f"round {i}: wrong parent")
        ops = row["ops"]
        if ops is None:
            if row["child"] is not None or row["size"] is not None:
                raise ValueError(f"round {i}: unexpected selection")
        else:
            child = apply(code, current, ops)
            if (type(row["size"]) is not int or child.states != row["size"] or
                    digest(asdict(child)) != row["child"]):
                raise ValueError(f"round {i}: wrong size or child")
            if row["kind"] == "greedy" and (len(ops) != 1 or child.states >= current.states):
                raise ValueError(f"round {i}: invalid greedy step")
            if child.states > best.states + 16:
                raise ValueError(f"round {i}: detour too large")
            _validate(code, word, child)
            current = child
            if child.states < best.states:
                best = child
        if row["restart"]:
            current = best
    if log.get("best") != digest(asdict(best)):
        raise ValueError("wrong best reader")
    return best
