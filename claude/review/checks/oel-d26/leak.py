"""Attribution check for D2.6 (PR 146), written from the table format only.

For each held-out table: is the planted direction (a, b) of the reference clause
equal, up to positive scaling, to the linear part of R' - L' in some row (one
backward step from the goal)?  If not, is it the linear part of the preimage of
such a direction (two backward steps)?  Uses only `task.rows` and `reference`.
"""
import json, sys
from math import gcd
from collections import Counter

def prim(v):
    g = gcd(abs(v[0]), abs(v[1]))
    return None if g == 0 else (v[0] // g, v[1] // g)

def pre(direction, row):          # linear part of direction . (L', R') as a function of (L, R)
    _, f, g = row
    a, b = direction
    return prim((a*f[0] + b*g[0], a*f[1] + b*g[1]))

cases = json.load(open(sys.argv[1]))["cases"]
depth = Counter(); rows_hit = Counter(); exact = 0
for c in cases:
    rows = c["task"]["rows"]; (cl,) = c["reference"]["clauses"]
    want = prim((cl[1], cl[2]))
    level = {prim((-1, 1))}; seen = set(level); found = None
    for d in (1, 2, 3):
        level = {pre(v, r) for v in level for r in rows} - {None} - seen
        if want in level: found = d; break
        seen |= level
    depth[found] += 1
    if found == 1:
        rows_hit[sum(pre((-1, 1), r) == want for r in rows)] += 1
print("tables", len(cases))
print("planted direction first appears after k backward steps from the goal:", dict(depth))
print("for k = 1: number of rows (of 4) whose next-gap direction is the planted one:", dict(sorted(rows_hit.items())))
