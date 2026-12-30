"""The difference of the two D2.7 measurements on 315 is a two-valued phase.

d(x) = P2(x) - P1(x) (guided minus size order).  Checks d in {-2, +2} for x >= 1,
d(F x) = -d(x), and finds the smallest low-bit-first automaton computing the sign
(Moore refinement on the product of the two readers, canonical words).
"""
import json, sys
BITS = int(sys.argv[2]) if len(sys.argv) > 2 else 18
rep = json.load(open(sys.argv[1])); rows = rep["rows"]
W = {r["method"]: r["winner"]["args"] for r in rep["runs"]}
A, B = W["ordered"], W["guided"]
def F(x):
    q = 0; out = []; n = x
    for _ in range(x.bit_length() + 2):
        q, o = rows[2*q + (n & 1)]; out.append(o); n >>= 1
    return sum(o << i for i, o in enumerate(out[1:]))
def price(a, x):
    s = p = 0
    while x:
        b = x & 1; p += a["pay"][2*s+b]; s = a["next"][2*s+b]; x >>= 1
    return p + a["end"][s]
d = lambda x: price(B, x) - price(A, x)
N = 1 << BITS
vals = {d(x) for x in range(1, N)}; flip = all(d(F(x)) == -d(x) for x in range(1, N))
print(f"x < 2^{BITS}: values of d on x >= 1: {sorted(vals)}; d(Fx) = -d(x) everywhere: {flip}; d(0) = {d(0)}")
# product automaton state = (sA, sB, running difference); explore along all words, canonical = ends in 1
start = (0, 0, 0); seen = {start}; todo = [start]; step = {}
while todo:
    s = todo.pop(); a, b, k = s
    for bit in (0, 1):
        t = (A["next"][2*a+bit], B["next"][2*b+bit], k + B["pay"][2*b+bit] - A["pay"][2*a+bit])
        step[s, bit] = t
        if t not in seen:
            seen.add(t); todo.append(t)
        if len(seen) > 5000: raise SystemExit("difference unbounded along prefixes")
out = {s: s[2] + B["end"][s[1]] - A["end"][s[0]] for s in seen}
print("product states with bounded running difference:", len(seen), "| outputs at state ends:", sorted(set(out.values())))
part = {s: out[s] for s in seen}
while True:
    sig = {s: (part[s], part[step[s, 0]], part[step[s, 1]]) for s in seen}
    if len(set(sig.values())) == len(set(part.values())): break
    part = sig
ids = {}; 
for s in sorted(seen): ids.setdefault(sig[s], len(ids))
print("minimal Moore machine for d (all low-first words):", len(ids), "states")
table = {}
for s in seen: table[ids[sig[s]]] = (out[s], ids[sig[step[s, 0]]], ids[sig[step[s, 1]]])
for k in sorted(table): print("  state", k, "value", table[k][0], "on 0 ->", table[k][1], "on 1 ->", table[k][2])
print("start state:", ids[sig[start]])
print("first values d(1..24):", [d(x) for x in range(1, 25)])
