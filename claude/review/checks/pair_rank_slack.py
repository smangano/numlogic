"""Does the exclusion of PR 66 depend on the sharp deadline?  Exact test with a looser deadline.

Run from the repository root (needs numpy, scipy and z3-solver):
    python3 -B claude/review/checks/pair_rank_slack.py CODE MEMORY EXTRA BITS [ALLOW]
    e.g.  python3 -B claude/review/checks/pair_rank_slack.py 13815 6 4 14

Reader (as in experiments/ClippedRankTrial.py of PR 66): one real charge per (scanner state, last MEMORY
(state, bit) pairs, next bit) and one per ending; S = sum of charges; R = max(0, S).
Validity for EXTRA extra ticks of deadline and allowance ALLOW:
    R(x) <= width(x) + ALLOW,   R(Fx) <= max(0, R(x) - 1),   R(x) = 0  =>  mu(x) <= c + EXTRA.
Necessary linear consequences, imposed on every orbit point x of every seed below 2^BITS, of the 17-bit
deadline attainers and of the PR 66 witnesses:
    S(x) <= hi(x)                    hi = 0 on cycles, else the least width(seed) + ALLOW - tick, and width(x) + ALLOW
    S(x) >= mu(x) - c - EXTRA - 1    when mu(x) > c + EXTRA   (the truth is strict; this is weaker)
    S(Fx) + 1 <= S(x)                when mu(Fx) > c + EXTRA
The either-or condition for the remaining points is left out, which only makes the system weaker.
A linear program finds an infeasible subsystem; Z3 then rechecks that subsystem in exact rational arithmetic.
"infeasible ... unsat" is therefore an exact exclusion of every reader of this memory, with real or integer
charges, on this finite sample.  "feasible" decides nothing.
"""
import sys, time
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, csr_matrix, hstack, identity
import z3
sys.path.insert(0, "claude/machines")
from show import dec, step

code, M, EXTRA, BITS = (int(v) for v in sys.argv[1:5])
ALLOW = int(sys.argv[5]) if len(sys.argv) > 5 else 0
C0 = {13815: 3, 40374: 4}[code]; CP = C0 + EXTRA
T = dec(code, 3); F = lambda x: step(T, 3, x)
t0 = time.time()
mu, nxt, budget = {}, {}, {}
def walk(seed):
    path = []; x = seed
    while x not in mu and x not in path:
        path.append(x)
        if x not in nxt: nxt[x] = F(x)
        x = nxt[x]
    if x not in mu:
        i = path.index(x)
        for y in path[i:]: mu[y] = 0
        path = path[:i]
    for y in reversed(path): mu[y] = mu[nxt[y]] + 1
WITNESS = {13815: [65552, 16733525, 67065173, 4150613, 8344917], 40374: [81924, 498, 2034, 8178, 82560, 83200]}[code]
for s in range(1 << 16, 1 << 17): walk(s)
seeds = list(range(1, 1 << BITS)) + WITNESS + [s for s in range(1 << 16, 1 << 17) if mu[s] == 17 + C0]
for s in seeds: walk(s)
assert all(mu[s] <= s.bit_length() + C0 for s in seeds)
for s in seeds:
    b = s.bit_length(); x = s; i = 0
    while True:
        v = b - i
        if budget.get(x, 10**9) <= v: break
        budget[x] = v
        if mu[x] == 0 and v <= 0: break
        x = nxt[x]; i += 1
U = list(budget)
for x in U: budget[x] = min(budget[x], x.bit_length())
KEYS = {}; memo = {}
def counts(x):
    if x not in memo:
        q, hist, ks = 0, (), []
        for i in range(x.bit_length()):
            b = (x >> i) & 1
            ks.append((q, hist, b)); hist = (hist + ((q, b),))[-M:] if M else (); q = T[(q, b)][0]
        ks.append((q, hist, None))
        memo[x] = Counter(KEYS.setdefault(k, len(KEYS)) for k in ks)
    return memo[x]
lo = lambda x: max(0, mu[x] - CP)
hi = lambda x: 0 if mu[x] == 0 else max(0, budget[x] + ALLOW)
rows, rhs, tag = [], [], []
for x in U:
    rows.append(Counter(counts(x))); rhs.append(hi(x)); tag.append(("upper", x))
    if lo(x) > 0:
        rows.append(Counter({k: -n for k, n in counts(x).items()})); rhs.append(-(lo(x) - 1)); tag.append(("lower", x))
    y = nxt[x]
    if mu[y] == 0:
        rows.append(Counter(counts(y))); rhs.append(0); tag.append(("cycle", y))
    elif lo(y) > 0:
        r = Counter(counts(y))
        for k, n in counts(x).items(): r[k] -= n
        rows.append(r); rhs.append(-1); tag.append(("descent", x))
nw, nr = len(KEYS), len(rows)
A = lil_matrix((nr, nw))
for i, r in enumerate(rows):
    for k, n in r.items():
        if n: A[i, k] = n
A = csr_matrix(A)
print(f"{code} memory {M}, deadline width + {CP}, allowance {ALLOW}, every seed below 2^{BITS} plus the 17-bit attainers and "
      f"PR 66 witnesses: {len(U)} orbit points, {nw} charges, {nr} rows", flush=True)
res = linprog(np.concatenate([np.zeros(nw), np.ones(nr)]), A_ub=hstack([A, -identity(nr)]).tocsr(), b_ub=np.array(rhs, float),
              bounds=[(None, None)] * nw + [(0, None)] * nr, method="highs")
assert res.status == 0, res.message
if res.fun <= 1e-7:
    print(f"  feasible without the either-or rows: nothing decided ({time.time() - t0:.0f} s)"); sys.exit()
sup = [i for i in range(nr) if -res.ineqlin.marginals[i] > 1e-9]
s = z3.SolverFor("QF_LRA"); s.set(timeout=300000)
W = {}
for i in sup:
    s.add(z3.Sum([n * W.setdefault(k, z3.Real(f"w{k}")) for k, n in rows[i].items() if n]) <= rhs[i])
verdict = s.check()
pts = sorted({tag[i][1] for i in sup})
print(f"  infeasible; exact recheck of the {len(sup)} rows with nonzero dual: {verdict}; rows by kind "
      f"{dict(Counter(tag[i][0] for i in sup))}; widths of the points involved {min(p.bit_length() for p in pts)} to "
      f"{max(p.bit_length() for p in pts)} ({time.time() - t0:.0f} s)")
if len(sup) <= 12:
    for i in sup:
        x = tag[i][1]; print(f"      {tag[i][0]:8s} {x} = {bin(x)[2:][::-1]} low first, entry tick {mu[x]}, bound {rhs[i]}")
