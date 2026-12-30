"""PR 151: recheck every row of d211-gaps.csv with my own tick for 14031."""
import csv, sys
rows = [[1, 1], [2, 0], [2, 1], [2, 0], [2, 0], [0, 1]]
def F(x):
    q = 0; out = []; n = x
    for _ in range(x.bit_length() + 2):
        q, o = rows[2*q + (n & 1)]; out.append(o); n >>= 1
    return sum(o << i for i, o in enumerate(out[1:]))
memo = {}
def via(x):
    if x in memo: return memo[x]
    t = 0; y = x; prev = None
    while y: prev = y; y = F(y); t += 1
    memo[x] = (t, prev); return memo[x]
R = list(csv.reader(open(sys.argv[1]))); print(R[0]); bad = 0; gaps = set()
for r in R[1:]:
    v = [int(z) for z in r]; d = v[0]; gaps.add(d)
    # try to interpret: columns named in header
    H = dict(zip(R[0], v))
    ks = list(H)
    rh = H[ks[1]]; a = via(rh); b = via(rh << d)
    ok1 = {a[1], b[1]} == {1, 2}
    ch = [k for k in ks if 'clock' in k.lower() or 'phase' in k.lower()]
    g = H[ch[0]] if ch else None
    ok2 = True
    if g is not None:
        c, e = via(g), via(g << d); ok2 = c[0] % 3 != e[0] % 3
    bad += not (ok1 and ok2)
print("rows", len(R) - 1, "gaps", min(gaps), "-", max(gaps), len(gaps), "| rows failing my recheck:", bad, "| distinct starts followed:", len(memo))
