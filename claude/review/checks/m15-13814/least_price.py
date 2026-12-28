"""Bad-cop check of the M15 results (PR 114, 342d48f): how much of the winning certificate does the referee already determine?

The private referee (oel/m15proof.py) accepts 240 nonnegative integers p with  p[u] >= p[v] + delta  on its 120 fixed edges.
Each row has one successor, so the least nonnegative solution is a longest-path computation on that fixed graph, with no search.
This script computes it, compares it with every winning table in examples/m15/procedures/report.json, and measures how often
blind tables pass.   Run from orbit-evolution-lab:  python3 -B ../claude/review/checks/m15-13814/least_price.py
"""
import json, random, sys
sys.path.insert(0, ".")
from oel.m15proof import EDGES, KEYS, accepts
succ = {u: (v, d) for u, v, d in EDGES}
p = {k: 0 for k in KEYS}; changed = True; rounds = 0
while changed and rounds < 1000:
    changed = False; rounds += 1
    for u, (v, d) in succ.items():
        if p[u] < p[v] + d: p[u] = p[v] + d; changed = True
least = [p[k] for k in KEYS]
print("edges", len(EDGES), "| least solution found in", rounds, "rounds | accepted by the referee:", accepts(least), "| largest price", max(least), "| nonzero entries", sum(x > 0 for x in least))
rows = [KEYS.index(u) for u in succ]
def tables(o):
    if isinstance(o, dict):
        for v in o.values(): yield from tables(v)
    elif isinstance(o, list):
        if len(o) == len(KEYS) and all(type(x) is int for x in o): yield o
        else:
            for v in o: yield from tables(v)
T = list(tables(json.load(open("examples/m15/procedures/report.json"))))
dist = {tuple(t) for t in T}
print("winning tables in report.json:", len(T), "| distinct:", len(dist), "| equal to the least solution on the 120 applicable rows:", sum(all(t[j] == least[j] for j in rows) for t in dist), "of", len(dist))
rng = random.Random(1); ok = 0; N = 200000
for _ in range(N):
    m = rng.randint(1, 8); t = [rng.randint(0, m) for _ in KEYS]; ok += accepts(t)
print(f"blind tables with entries uniform in 0..m (m random in 1..8) accepted: {ok} of {N}")
# how many free choices does a certificate have?  shift every price on one cycle-component by a constant: still accepted
print("accepted after adding 3 to every entry:", accepts([x + 3 for x in least]))
