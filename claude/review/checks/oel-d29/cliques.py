"""Independent check of the two D2.9 lower bounds for 14031 (PR 149), own tick.

Labels: for 1 <= x < 2^16, follow the orbit to the first zero (route = last
positive value, time = number of ticks) or to a repeated nonzero value (no label).
A pair of low-first prefixes (k1, p1), (k2, p2) is in conflict when one positive
high part h gives x_i = p_i + 2^k_i * h, both below 2^16 and both labelled, with
different routes (route bound) or different times mod 3 (clock bound).
Every published set must be pairwise in conflict; its size is then a lower bound
on the states of any low-first reader (Myhill-Nerode).  Also: is the clique maximal
(can any other prefix be added)?
"""
import json, sys
from itertools import combinations
d = json.load(open(sys.argv[1])); rows = d["rows"]; W = 16; N = 1 << W
def F(x):
    q = 0; out = []; n = x
    for _ in range(x.bit_length() + 2):
        q, o = rows[2*q + (n & 1)]; out.append(o); n >>= 1
    return sum(o << i for i, o in enumerate(out[1:]))
memo = {}                                   # x -> (route, time) or None
def label(x):
    path = []; pos = {}
    y = x
    while True:
        if y in memo: res = memo[y]; break
        if y == 0: res = (None, 0); break   # only reached as a successor
        if y in pos: res = None; break
        pos[y] = len(path); path.append(y); y = F(y)
    for z in reversed(path):
        if res is None: memo[z] = None
        else:
            r, t = res
            res = (z if t == 0 else r, t + 1); memo[z] = res
    return memo[x] if x in memo else res
lab = [None] + [label(x) for x in range(1, N)]
cnt = [sum(1 for l in lab[1:] if l and l[0] == 1), sum(1 for l in lab[1:] if l and l[0] == 2), sum(1 for l in lab[1:] if l is None)]
print("starts below 2^16: via 1:", cnt[0], "via 2:", cnt[1], "other cycles:", cnt[2], "| published:", d["cases"][-1]["counts"])
def conflict(a, b, kind):
    (k1, p1), (k2, p2) = a, b
    h = 1
    while p1 + (h << k1) < N and p2 + (h << k2) < N:
        l1, l2 = lab[p1 + (h << k1)], lab[p2 + (h << k2)]
        if l1 and l2 and ((l1[0] != l2[0]) if kind == "route" else ((l1[1] - l2[1]) % 3 != 0)): return h
        h += 1
    return None
allp = [(k, p) for k in range(W) for p in range(1 << k)]
for kind in ("route", "clock"):
    S = [tuple(x) for x in d["cases"][-1][kind]["prefixes"]]
    bad = [(a, b) for a, b in combinations(S, 2) if conflict(a, b, kind) is None]
    print(kind, "published set size", len(S), "| distinct:", len(set(S)) == len(S), "| pairs not in conflict:", len(bad), bad[:3])
    ext = 0
    for q in allp:
        if q in S: continue
        if all(conflict(q, s, kind) is not None for s in S): ext += 1
        if ext: break
    print("   some other prefix conflicts with every member (set not maximal):", bool(ext))
    for cut in d["cases"][-1]["cuts"]:
        key = kind + "Proof"; T = [tuple(x) for x in cut[key]["prefixes"]]
        if any(conflict(a, b, kind) is None for a, b in combinations(T, 2)): print("   cut", cut["k"], "FAILS")
    print("   all 16 single-cut sets pairwise in conflict; sizes:", [len(c[kind + "Proof"]["prefixes"]) for c in d["cases"][-1]["cuts"]])
