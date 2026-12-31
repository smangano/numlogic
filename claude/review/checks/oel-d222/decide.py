"""Review of D2.22a. Decide by linear programming whether ANY nonnegative weights work, on all inputs, not a sample.
Language A: width + nonnegative combination of the 29 counts. Language B: width + a free nonnegative charge for every
(joint register state, digit) and every joint final state, 24 joint states. Price must not rise over g ticks.
A feasible answer is rounded and rechecked exactly on small inputs; infeasible answers rest on the LP solver (HiGHS), not Lean.
Run from orbit-evolution-lab: python3 -B ../claude/review/checks/oel-d222/decide.py 9450 14252 14235 (default: all 30 tasks)"""
import json, sys, time
from collections import deque
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path.cwd()))
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from oel import d222search as S, scanner
R0 = (0, 0, 0, 0); JOINT = [(a, b, c, d) for a in (0, 1) for b in (0, 1) for c in (0, 1) for d in (0, 1, 2)]; JI = {r: i for i, r in enumerate(JOINT)}
def adv(T, r, b): return (b, 1 - r[1], r[2] ^ b, T[2*r[3] + b][0])
def rowA(r, b):          # b = 2 means end; width handled as constant
    v = {}
    if b < 2: v[b] = 1
    j = 2
    for val, (_, n) in zip(r, S.REGISTERS): v[j + 3*val + b] = 1; j += 3*n
    return v
def rowB(r, b): return {3*JI[r] + b: 1}
def graph(T, g):
    """Nodes: (step capped at g, scanner states, input reader or None when finished, output reader or None)."""
    starts = [(0, (0,)*g, x, y) for x in ("end", R0) for y in ("end", R0)]   # "end" = finished before any digit
    edges = []; seen = {}; todo = deque()
    def node(s):
        if s not in seen: seen[s] = len(seen); todo.append(s)
        return seen[s]
    init = [(node((0, (0,)*g, None if x == "end" else R0, None if y == "end" else R0)), x == "end", y == "end") for _, _, x, y in starts]
    while todo:
        s = todo.popleft(); u = seen[s]; phase, qs, X, Y = s
        for a in ((0,) if X is None else (0, 1)):
            for topx in ((False, True) if X is not None and a == 1 else (False,)):
                bit = a; nq = []; valid = True
                for k, q in enumerate(qs):
                    if phase < k: nq.append(q); valid = False; continue   # tick k+1 has nothing to read yet
                    q2, bit2 = T[2*q + bit]; nq.append(q2)
                    if phase == k: valid = False; bit = None               # first emission of tick k+1 is dropped
                    else: bit = bit2; valid = True
                    if bit is None: nq += list(qs[k+1:]); break
                nx = None if X is None else adv(T, X, a); cx = [] if X is None else [(X, a)]
                if topx: cx.append((nx, 2)); nx = None
                if not valid: outs = [(Y, [])]
                else:
                    o = bit
                    if Y is None: outs = [] if o else [(None, [])]
                    else:
                        ny = adv(T, Y, o); outs = [(ny, [(Y, o)])]
                        if o: outs.append((None, [(Y, o), (ny, 2)]))
                for ny, cy in outs: edges.append((u, node((min(phase+1, g), tuple(nq), nx, ny)), cx, cy))
    def quiet(q):            # reads zeros forever without emitting a one
        for _ in range(4):
            q, o = T[2*q]
            if o: return False
        return True
    acc = [i for s, i in seen.items() if s[0] == g and all(map(quiet, s[1])) and s[2] is None and s[3] is None]
    return len(seen), init, edges, acc
def decide(T, g, row, nvar):
    n, init, edges, acc = graph(T, g)
    back = [[] for _ in range(n)]
    for u, v, _, _ in edges: back[v].append(u)
    good = set(acc); st = list(acc)
    while st:
        for u in back[st.pop()]:
            if u not in good: good.add(u); st.append(u)
    I, J, V, rhs = [], [], [], []; k = 0
    def add(phi, cy, cx, const):     # phi-terms + (price of cy) - (price of cx) + const <= 0
        nonlocal k; acc_ = {}
        for i, c in phi: acc_[nvar + i] = acc_.get(nvar + i, 0) + c
        for sgn, cs in ((1, cy), (-1, cx)):
            for r, b in cs:
                if b < 2: const += sgn
                for j, c in row(r, b).items(): acc_[j] = acc_.get(j, 0) + sgn*c
        for j, c in acc_.items():
            if c: I.append(k); J.append(j); V.append(c)
        rhs.append(-const); k += 1
    for u, v, cx, cy in edges:
        if u in good and v in good: add([(u, 1), (v, -1)], cy, cx, 0)
    for a in acc: add([(a, 1)], [], [], 0)
    for i, ex, ey in init:
        if i in good: add([(i, -1)], [(R0, 2)] if ey else [], [(R0, 2)] if ex else [], 0)
    A = coo_matrix((V, (I, J)), shape=(k, nvar + n))
    r = linprog(np.r_[np.ones(nvar), np.zeros(n)], A_ub=A, b_ub=rhs, bounds=[(0, None)]*nvar + [(None, None)]*n, method="highs")
    return {0: "yes", 2: "no"}.get(r.status, f"status {r.status}"), (r.x[:nvar] if r.status == 0 else None), len(good)
def price(T, w, row, x):
    r = R0; p = x.bit_length(); 
    while x: b = x & 1; p += sum(w[j]*c for j, c in row(r, b).items()); r = adv(T, r, b); x >>= 1
    return p + sum(w[j]*c for j, c in row(r, 2).items())
def job(task):
    T = scanner.table(task["rows"]); out = {}; t = time.time()
    for g in (1, 2):
        for name, row, nv in (("A", rowA, 29), ("B", rowB, 72)):
            ans, w, size = decide(T, g, row, nv)
            if w is not None and any(price(T, w, row, scanner.orbit(T, x, g)[-1]) > price(T, w, row, x) + 1e-6 for x in range(1 << 11)): ans = "yes, but FAILS recheck"
            out[name, g] = ans
            if w is not None and len(sys.argv) > 1: out[name, g, "weights"] = {(S.ALPHABET[j] if name == "A" else (JOINT[j//3], j % 3)): round(float(v), 4) for j, v in enumerate(w) if v > 1e-9}
    return task["code"], task["kind"], out, time.time() - t
if __name__ == "__main__":
    tasks = json.load(open("examples/d2/d222/tasks.json"))["tasks"]; want = set(map(int, sys.argv[1:]))
    tasks = [t for t in tasks if not want or t["code"] in want]
    rep = {r["code"]: r for r in json.load(open("examples/d2/d222/report.json"))["results"]}
    with ProcessPoolExecutor(3) as ex:
        for c, kind, out, t in ex.map(job, tasks):
            r = rep[c]; known = "solved" if r["price"] else "excluded " + ",".join(str(e["gap"]) for e in r["exclusions"]) if r["exclusions"] else "undecided"
            print(c, kind, "| report:", known, "| direct" if r["direct"] else "|", out, f"{t:.1f}s", flush=True)
