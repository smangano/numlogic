"""Finite check E: once a defect-free tape is W crystal up to 3 cells below its top, its future is a finite-state rule
on (phase, width mod 10, top 3 cells) plus a width counter.  List every class, follow it until the class repeats,
and report the net width change over the cycle."""
import sys
from srs import F, Q
from lodd import encode
import builtins
_p = builtins.print; builtins.print = lambda *a, **k: None
from lemmas import crystal
builtins.print = _p

def state(i, u):
    n = u.bit_length(); top3 = u >> (n - 3)
    body = u & ((1 << (n - 3)) - 1)
    ok = body == crystal(i, n - 3)
    return (i, n % 10, top3), n, ok

classes = {}
for i in range(6):
    for n in range(40, 50):
        for top3 in range(4, 8):
            u = crystal(i, n - 3) | (top3 << (n - 3))
            if encode(i, u) is None: continue
            classes[(i, n % 10, top3)] = u
print("defect-free classes (phase, width mod 10, top 3 cells):", len(classes))
drifts = {}; closed = True; maxexc = 0
for key, u0 in sorted(classes.items()):
    i, u = key[0], u0; seen = {}; t = 0
    while True:
        st, n, ok = state(i, u)
        if not ok: closed = False; break
        if st not in classes: classes_missing = st; closed = False; break
        if st in seen:
            t0, n0 = seen[st]; drifts[key] = (n - n0, t - t0, st); break
        seen[st] = (t, n)
        u = F(u ^ Q[i]); i = (i + 1) % 6; t += 1
        maxexc = max(maxexc, u.bit_length() - u0.bit_length())
print("regime closed (always crystal up to 3 below the top, class always in the list):", closed)
from collections import Counter
print("net width change per cycle -> number of classes:", dict(Counter(d[0] for d in drifts.values())))
print("cycle lengths:", dict(Counter(d[1] for d in drifts.values())))
print("largest width gain seen before settling:", maxexc)
cyc = sorted({d[2] for d in drifts.values()})
print("classes on cycles:", len(cyc))
