"""Independently replay a logged ancestry with the generic Python products.

The path check does not certify beam selection or other branches. Python's
tables are larger than the search worker's. An oversized replay fails explicitly
before it can be mistaken for a complete certificate.
"""

from collections import Counter
from hashlib import sha256
from struct import Struct

from oel.grouping_graph import score, verify
from oel.grouping_product import certify, product
from oel.grouping_reader import bounded_normalize
from oel.grouping_search import FLAT, observation, signature
from oel.grouping_validation import Result

TEMP_LIMIT = 1 << 20
CUT_LIMIT = 200_000
VERTEX_LIMIT = 1_024


def fingerprint(joint):
    row = Struct("<iii")
    h = sha256()
    for (zero, one), label in zip(joint.step, joint.label, strict=True):
        h.update(row.pack(zero, one, -1 if label is None else label))
    return h.hexdigest()


def _path(log, at):
    if type(at) is not int or not 1 <= at <= len(log):
        raise ValueError("expected a 1-based attempt number")
    path = []
    while at:
        row = log[at - 1]
        if len(row) != 15 or row[3] != "ok":
            raise ValueError(f"attempt {at} is not an admitted reader")
        parent, i, j = row[:3]
        if any(type(k) is not int for k in (parent, i, j)):
            raise ValueError(f"attempt {at} has non-integer ancestry")
        if at == 1:
            if (parent, i, j) != (0, -1, -1):
                raise ValueError("invalid initial reader")
        elif not 1 <= parent < at:
            raise ValueError(f"invalid parent of attempt {at}")
        path.append((at, row))
        at = parent
    return reversed(path)


def _split(parent, edge, cycle_only):
    edges = parent.graph.edges
    degree = Counter(i for i, _ in edges)
    if edge not in edges or degree[edge[0]] < 2:
        raise ValueError("not a proper edge split")
    if cycle_only:
        cycle = parent.proof.cycle
        first = next(((i, j) for i, j in zip(cycle, cycle[1:] + cycle[:1])
                      if degree[i] > 1), None)
        if edge != first:
            raise ValueError(f"expected first proper cycle split {first}, got {edge}")
    return parent.graph.split(edge)


def _rebuild(code, obs, parent, row, cycle_only):
    def check(field, actual, expected):
        if actual != expected:
            raise ValueError(f"{field}: got {actual}, expected {expected}")

    for field, size, limit in (("states", row[4], TEMP_LIMIT),
                               ("vertices", row[6], VERTEX_LIMIT),
                               ("forward", row[8], TEMP_LIMIT),
                               ("cuts", row[9], CUT_LIMIT)):
        if size > limit:
            raise OverflowError(f"{field}={size} exceeds replay limit {limit}")

    raw = FLAT if parent is None else _split(parent, (row[1], row[2]), cycle_only)
    joint, _ = bounded_normalize(obs, raw, limit=TEMP_LIMIT)
    del raw
    check("states", joint.states, row[4])
    check("reader hash", fingerprint(joint), row[5])
    check("vertices", len(joint.moves), row[6])
    if parent is not None:
        check("split vertices", len(joint.moves), len(parent.graph.joint.moves) + 1)
        if joint.states < parent.graph.joint.states:
            raise ValueError("reader shrank after refinement")

    graph = product(code, joint, limit=TEMP_LIMIT)
    edges = graph.edges
    check("edges", len(edges), row[7])
    check("forward", len(graph.step), row[8])
    pairs, cuts = certify(code, joint, graph.witnesses, limit=CUT_LIMIT)
    check("cuts", len(cuts), row[9])
    proof = score(joint.moves, edges)
    verify(joint.moves, edges, proof)
    check("rate", str(proof.rate), row[10])
    check("allowance", str(proof.allowance), row[11])
    check("A", signature(joint.moves, edges)[0], row[12])
    check("cycle", proof.cycle, tuple(row[13]))
    return Result(graph, proof, pairs, cuts)


def replay(run, at):
    """Rebuild attempts from root through at, returning the final Result.

    Each graph uses new witnesses for all edges and independent coverage of
    omissions. The worker's temporary allocation peak is not a proof input.
    """
    code = run["code"]
    obs = observation(code)
    cycle_only = run["policy"] == "cycle"
    result = None
    for attempt, row in _path(run["log"], at):
        try:
            result = _rebuild(code, obs, result, row, cycle_only)
        except (ValueError, OverflowError) as error:
            raise type(error)(f"attempt {attempt}: {error}") from error
    return result
