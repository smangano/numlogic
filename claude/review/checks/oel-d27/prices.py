"""Independent check of the three D2.7 winners on 315 (PR 147), own tick and own reader.

Checks for x < 2^BITS: width(x) <= P(x); P(F^2 x) <= P(x); guided == random;
and looks for a relation between the two measurements P1 (size order = M14) and
P2 (guided): values taken by P2(x) - P1(F x), P2(x) - P1(x), P1(x) - P2(F x),
and whether P1(x) + P1(F x) == P2(x) + P2(F x).
"""
import json, sys
from collections import Counter
BITS = int(sys.argv[2]) if len(sys.argv) > 2 else 16
rep = json.load(open(sys.argv[1])); rows = rep["rows"]

def F(x):
    q = 0; out = []; n = x
    for _ in range(x.bit_length() + 2):
        q, o = rows[2*q + (n & 1)]; out.append(o); n >>= 1
    y = 0
    for i, o in enumerate(out[1:]): y |= o << i
    return y

def price(a, x):
    s = 0; p = 0
    while x:
        b = x & 1; p += a["pay"][2*s + b]; s = a["next"][2*s + b]; x >>= 1
    return p + a["end"][s]

W = {r["method"]: r["winner"]["args"] for r in rep["runs"]}
N = 1 << BITS; Fx = [F(x) for x in range(N)]
P = {m: [price(a, x) for x in range(N)] for m, a in W.items()}
big = lambda y, m: price(W[m], y)
for m in W:
    wid = all(x.bit_length() <= P[m][x] for x in range(N))
    mono = max(big(F(Fx[x]), m) - P[m][x] for x in range(N))
    one = max(big(Fx[x], m) - P[m][x] for x in range(N))
    print(f"{m}: states {len(W[m]['end'])}; width <= P: {wid}; max P(F^2 x) - P(x): {mono}; max P(F x) - P(x): {one}")
print("guided == random on all x:", P["guided"] == P["random"])
P1, P2 = P["ordered"], P["guided"]
P1F = [big(y, "ordered") for y in Fx]; P2F = [big(y, "guided") for y in Fx]
for name, v in (("P2(x) - P1(Fx)", [P2[x] - P1F[x] for x in range(1, N)]),
                ("P2(x) - P1(x)", [P2[x] - P1[x] for x in range(1, N)]),
                ("P1(x) - P2(Fx)", [P1[x] - P2F[x] for x in range(1, N)]),
                ("[P1(x)+P1(Fx)] - [P2(x)+P2(Fx)]", [P1[x] + P1F[x] - P2[x] - P2F[x] for x in range(1, N)])):
    c = Counter(v); print(name, "values:", sorted(c.items())[:12])
