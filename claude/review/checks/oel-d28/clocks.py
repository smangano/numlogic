"""Independent check of the D2.8 clocks (PR 148) and a look at 14031, own tick.

Rows are read from the saved panel only for the six (next, out) pairs.
"""
import json, sys
from collections import Counter
BITS = int(sys.argv[2]) if len(sys.argv) > 2 else 18
R = {c["code"]: c["rows"] for c in json.load(open(sys.argv[1]))["cases"]}
def tick(rows):
    def F(x):
        q = 0; out = []; n = x
        for _ in range(x.bit_length() + 2):
            q, o = rows[2*q + (n & 1)]; out.append(o); n >>= 1
        return sum(o << i for i, o in enumerate(out[1:]))
    return F
N = 1 << BITS
v2 = lambda x: (x & -x).bit_length() - 1
tests = {315: (2, lambda x: 0 if x == 0 else v2(x) % 2),
         1494: (3, lambda x: x.bit_length() % 3),
         18015: (3, lambda x: 0 if x == 0 else (x.bit_length() + 1) % 3)}
for code, (g, c) in tests.items():
    F = tick(R[code])
    pos = all(c(F(x)) == (c(x) + 1) % g for x in range(1, N))
    mov = all(c(F(x)) == (c(x) + 1) % g for x in range(0, N) if F(x) != x)
    print(f"{code}: g = {g}; positive scope holds: {pos}; moving scope holds: {mov}; F(0) = {F(0)}; width changes: {sorted(Counter(F(x).bit_length() - x.bit_length() for x in range(1, N)).items())}")
# 14031 small-input facts (the basin loop that followed was too slow and is removed; see results-14031.txt)
F = tick(R[14031]); M = 1 << min(BITS, 16)
print("14031: F(0), F(1), F(2), F(3) =", F(0), F(1), F(2), F(3), "| width changes on x >= 1:", sorted(Counter(F(x).bit_length() - x.bit_length() for x in range(1, M)).items()))
into0 = Counter(x for x in range(1, M) if F(x) == 0); print("14031: positive x with F(x) = 0:", sorted(into0)[:10])
