"""Common proposal pool. No certificate, weights or prior search outcomes as input."""
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "claude" / "automata"))
from mach import comp_init, comp_step, rows_of

CODES = (13815, 40374)
MAX_READER, MAX_JOINT = 320, 2048


def specs():
    counters = [("none", 0)] + list(product(
        ("clock", "ones", "zeros", "run", "zrun"), range(2, 5)))
    choices = [(h, g, k, m) for h, g, (k, m) in product(range(1, 6), range(5), counters)]
    return sorted(choices, key=lambda s: (s[0] + s[1] + s[3], s))


def count(kind, m, current, b):
    if kind == "none":
        return 0
    if kind == "clock":
        return (current + 1) % m
    if kind in ("ones", "zeros"):
        return (current + (b == (kind == "ones"))) % m
    if kind in ("run", "zrun"):
        return (current + 1) % m if b == (kind == "run") else 0
    raise ValueError(kind)


def reader(rows, spec):
    h, depth, kind, m = spec
    queue = [((), comp_init(depth), 0)]
    index = {queue[0]: 0}
    dfa = []
    for recent, layers, v in queue:
        for b in (0, 1):
            nxt = ((recent + (b,))[-h:], comp_step(rows, layers, b)[0],
                   count(kind, m, v, b))
            if nxt not in index:
                index[nxt] = len(queue)
                queue.append(nxt)
            dfa.append(index[nxt])
    return tuple(dfa)


def joint(rows, dfa):
    # Drop the first emitted bit before the output reader starts.
    starts = [(rows[b][0], dfa[b], 0) for b in (0, 1)]
    nodes = list(dict.fromkeys(starts))
    index = {u: i for i, u in enumerate(nodes)}
    edges = []
    for q, a, r in nodes:
        for b in (0, 1):
            q2, z = rows[2*q+b]
            v = (q2, dfa[2*a+b], dfa[2*r+z])
            if v not in index:
                index[v] = len(nodes)
                nodes.append(v)
            edges.append(index[v])
    return [index[u] for u in starts], nodes, edges


def signature(dfa):
    return sha256(json.dumps(dfa, separators=(",", ":")).encode()).hexdigest()


def pool(code):
    rows = rows_of(code)
    seen, kept, counts = {}, [], dict(descriptions=0, duplicate=0, reader_cap=0, joint_cap=0)
    for spec in specs():
        counts["descriptions"] += 1
        dfa = reader(rows, spec)
        if dfa in seen:
            counts["duplicate"] += 1
            continue
        seen[dfa] = spec
        if len(dfa)//2 > MAX_READER:
            counts["reader_cap"] += 1
            continue
        graph = joint(rows, dfa)
        if len(graph[1]) > MAX_JOINT:
            counts["joint_cap"] += 1
            continue
        kept.append((spec, dfa, graph))
    counts["retained"] = len(kept)
    return counts, kept
