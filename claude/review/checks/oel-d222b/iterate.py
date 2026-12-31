"""Review of D2.22b. The memory family that solved 13815 and 40374 earlier (last k digits, d copies of the scanner in series,
one optional counter mod 2, 3 or 4: position, ones, zeros, current run of ones, current run of zeros),
on all twelve tables, with an exact all-input linear program instead of the 24-state cap. Solver only (HiGHS), rechecked on small inputs.
Run from orbit-evolution-lab: python3 -B ../claude/review/checks/oel-d222b/iterate.py [max reader states] [seconds per table]"""
import json, sys, time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path.cwd()))
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from oel import scanner
CODES = (315, 5022, 13814, 13815, 13820, 14247, 17169, 28706, 28935, 40338, 40374, 40554)
rows = lambda c: [[c // 6**i % 6 // 2, c // 6**i % 6 % 2] for i in range(6)]
def count(kind, m, v, b):
    if kind == "position": return (v+1) % m
    if kind == "ones": return (v+b) % m
    if kind == "zeros": return (v+1-b) % m
    if kind == "run1": return (v+1) % m if b else 0
    if kind == "run0": return 0 if b else (v+1) % m
    return 0
KINDS = [("none", 1)] + [(k, m) for k in ("position", "ones", "zeros", "run1", "run0") for m in (2, 3, 4)]
def reader(T, k, d, kind="none", m=1):
    """States: (last k digits, short prefixes kept apart; states of d scanners in series; how many have started)."""
    root = ("", (0,)*d, 0, 0); ids = {root: 0}; order = [root]; nxt = []
    for h, qs, ph, v in order:
        for b in (0, 1):
            bit = b; nq = list(qs)
            for i in range(d):
                if ph < i: break
                q, o = T[2*qs[i] + bit]; nq[i] = q
                if ph == i: break
                bit = o
            s = ((h + str(b))[-k:] if k else "", tuple(nq), min(ph+1, d), count(kind, m, v, b))
            if s not in ids: ids[s] = len(order); order.append(s)
            nxt.append(ids[s])
    return tuple(nxt)
def fit(T, R, g, limit, budget):
    n = len(R)//2
    def quiet(q):
        for _ in range(4):
            q, o = T[2*q]
            if o: return False
        return True
    seen = {}; todo = []; E = []
    def node(s):
        if s not in seen: seen[s] = len(seen); todo.append(s)
        return seen[s]
    init = [(node((0, (0,)*g, X, Y)), X < 0, Y < 0) for X in (-1, 0) for Y in (-1, 0)]
    for s in todo:
        if len(seen) > limit: return "big", None
        u = seen[s]; ph, qs, X, Y = s
        for a in ((0,) if X < 0 else (0, 1)):
            nq = list(qs); bit = a; valid = True
            for i in range(g):
                if ph < i: valid = False; break
                q, o = T[2*qs[i] + bit]; nq[i] = q
                if ph == i: valid = False; break
                bit = o
            xs = [(-1, ())] if X < 0 else [(R[2*X+a], (2*X+a,))]
            if X >= 0 and a: xs.append((-1, (2*X+a, 2*n + R[2*X+a])))
            if not valid: ys = [(Y, ())]
            elif Y < 0: ys = [] if bit else [(-1, ())]
            else:
                ys = [(R[2*Y+bit], (2*Y+bit,))]
                if bit: ys.append((-1, (2*Y+bit, 2*n + R[2*Y+bit])))
            for nx, cx in xs:
                for ny, cy in ys: E.append((u, node((min(ph+1, g), tuple(nq), nx, ny)), cx, cy))
    acc = [i for s, i in seen.items() if s[0] == g and s[2] < 0 and s[3] < 0 and all(map(quiet, s[1]))]
    N = len(seen); back = [[] for _ in range(N)]
    for u, v, _, _ in E: back[v].append(u)
    good = set(acc); st = list(acc)
    while st:
        for u in back[st.pop()]:
            if u not in good: good.add(u); st.append(u)
    I, J, V = [], [], []; k = 0; m = 3*n
    def add(phi, cy, cx):
        nonlocal k
        row = {}
        for j, c in phi: row[m+j] = row.get(m+j, 0) + c
        for j in cy: row[j] = row.get(j, 0) + 1
        for j in cx: row[j] = row.get(j, 0) - 1
        for j, c in row.items():
            if c: I.append(k); J.append(j); V.append(c)
        k += 1
    for u, v, cx, cy in set(E):
        if u in good and v in good: add([(u, 1), (v, -1)], cy, cx)
    for a in acc: add([(a, 1)], (), ())
    for i, ex, ey in init:
        if i in good: add([(i, -1)], (2*n,) if ey else (), (2*n,) if ex else ())
    r = linprog(np.r_[np.ones(m), np.zeros(N)], A_ub=coo_matrix((V, (I, J)), shape=(k, m+N)).tocsr(), b_ub=np.zeros(k),
                bounds=[(1, None)]*(2*n) + [(0, None)]*n + [(None, None)]*N, method="highs", options=dict(time_limit=max(1, budget)))
    if r.status == 2: return "no", None
    return ("yes", r.x[:m]) if r.status == 0 else ("unresolved", None)
def price(R, w, x):
    q = 0; p = 0; n = len(R)//2
    while x: i = 2*q + (x & 1); p += w[i]; q = R[i]; x >>= 1
    return p + w[2*n + q]
def job(a):
    c, cap, secs = a; T = scanner.table(rows(c)); t0 = time.time(); tried = 0; log = []; big = set()
    pool = sorted({R: (len(R)//2, k, d, kind, m) for k in range(6) for d in range(5) for kind, m in KINDS
                   for R in [reader(T, k, d, kind, m)] if len(R)//2 <= cap}.items(), key=lambda z: z[1])
    for R, (n, k, d, kind, m) in pool:
        for g in (1, 2):
            left = secs - (time.time() - t0)
            if left < 1: return c, None, tried, log, "time"
            ans, w = fit(T, R, g, 12000, left); tried += 1
            if ans == "yes":
                ok = all(price(R, w, scanner.orbit(T, x, g)[-1]) <= price(R, w, x) + 1e-5 for x in range(1 << 12))
                return c, dict(states=n, digits=k, scanners=d, counter=f'{kind} mod {m}', stride=g, recheck=ok, seconds=round(time.time()-t0, 1)), tried, log, ""
            if ans != "no": log.append((n, g, ans))
    return c, None, tried, log, "all tried"
if __name__ == "__main__":
    cap = int(sys.argv[1]) if len(sys.argv) > 1 else 120; secs = float(sys.argv[2]) if len(sys.argv) > 2 else 200
    with ProcessPoolExecutor(4) as ex:
        for c, hit, tried, log, why in ex.map(job, [(c, cap, secs) for c in CODES]):
            print(c, hit or "nothing", f"({tried} fits)", why, "unresolved:" if log else "", log[:4], len(log), flush=True)
