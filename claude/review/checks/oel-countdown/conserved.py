"""Direct control for PR 136 (five-state countdown): the complete space of additive
conservation laws of a scanner, by exact linear algebra on its rows. No search.

Unknowns: a = weight of an input 1, b = weight of an output 1 (zeros weigh 0, which
padding forces), phi_q = potential of state q with phi_start = 0.
Row (q, bit) -> (q', out):   a*bit - b*out = phi_q' - phi_q.
Any solution with b != 0 gives  a*ones(x) - b*ones(all emissions) = phi_final over a scan.
Prints a basis of the solution space for the original table and for the altered one.
"""
from fractions import Fraction as Fr
import sys
def nullspace(M):
    M = [r[:] for r in M]; n = len(M[0]); piv = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; v = M[r][c]; M[r] = [x / v for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [x - f*y for x, y in zip(M[i], M[r])]
        piv.append(c); r += 1
    out = []
    for f in [c for c in range(n) if c not in piv]:
        v = [Fr(0)]*n; v[f] = Fr(1)
        for i, c in enumerate(piv): v[c] = -M[i][f]
        out.append(v)
    return out
def laws(rows, ns):
    # variables: a, b, phi_1..phi_{ns-1}
    M = []
    for q in range(ns):
        for bit in (0, 1):
            q2, o = rows[2*q+bit]
            row = [Fr(0)]*(2 + ns - 1); row[0] = Fr(bit); row[1] = Fr(-o)
            if q2: row[1 + q2] -= 1
            if q: row[1 + q] += 1
            M.append(row)
    return nullspace(M)
ORIG = [(0,0),(1,0),(2,0),(3,0),(2,0),(2,1),(4,0),(4,1),(2,1),(3,1)]   # A B C P Q as 0..4, from notes/countdown-block-probe.md
ALT = ORIG[:]; ALT[2] = (2, 1)                                          # flip the emission on state 1, bit 0
for name, rows in (("original", ORIG), ("altered", ALT)):
    B = laws(rows, 5)
    print(name, "| dimension of the space of additive laws:", len(B), "| basis (a, b, phi_B, phi_C, phi_P, phi_Q):", [[str(x) for x in v] for v in B])
