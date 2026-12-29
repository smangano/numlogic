"""Independent recomputation for PR 128: the literal G/S word graph of the 91 released 1494 records plus GGGG.

Vertices: the empty word and every proper suffix of a forbidden word (the future-looking contexts of
lean/OELGroupingExclusions.lean).  For a vertex t and a move i with no forbidden word a prefix of i+t, there is an edge
from context(i+t) (the longest vertex that is a prefix of i+t) to t, of weight b*gain(i) - a, gain G = +1, S = -2.
Reports the vertex and edge counts, whether a positive cycle exists at rate a/b = 1/6 and at slightly smaller rates,
and the least allowance: the largest weight of a walk from any vertex to the empty context (Bellman-Ford, exact integers).
Written from the definitions; uses none of Codex's graph code.  Run from the repository root:
python3 claude/review/checks/oel-groupings/wordgraph.py"""
import json
from pathlib import Path
rs = json.loads(Path('orbit-evolution-lab/experiments/groupings-audit/fixture.json').read_bytes())
words = tuple(r['word'] for r in rs) + ('GGGG',)
V = {''} | {w[i:] for w in words for i in range(1, len(w))}
def ctx(w):
    for n in range(len(w), -1, -1):
        if w[:n] in V: return w[:n]
E = [(ctx(m + t), t, m) for t in V for m in 'GS' if not (m + t).startswith(words)]
print("words", len(words), "vertices", len(V), "edges", len(E))
def run(a, b):
    """dist[s] = largest weight of a walk s -> '' ; returns (has positive cycle, max dist)"""
    NEG = None; dist = {v: NEG for v in V}; dist[''] = 0
    for rnd in range(len(V) + 1):
        ch = False
        for s, t, m in E:
            if dist[t] is None: continue
            c = dist[t] + b * (1 if m == 'G' else -2) - a
            if dist[s] is None or c > dist[s]: dist[s] = c; ch = True
        if not ch: return False, max(d for d in dist.values() if d is not None)
    return True, None
for a, b in ((1, 6), (16, 97), (1, 7), (3, 13)):
    print(f"rate {a}/{b}: positive cycle {run(a, b)[0]}; least allowance (scaled by {b}) {run(a, b)[1]}")
