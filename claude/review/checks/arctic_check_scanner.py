"""Independent check of a lock certificate from arctic_sat_scanner.py (plain max-plus arithmetic, no solver).

Usage (repository root): python3 claude/review/checks/arctic_check_scanner.py CODE cert.json [bits]
Checks every rule inequality, then replays real runs: the value u_i . M_w . v never rises and drops at each strict lock.
"""
import sys, json, random
sys.path.insert(0, "claude/review/checks"); sys.path.insert(0, "claude/machines")
from arctic_sat_scanner import system
NEG = float("-inf")
def fix(x): return NEG if x is None else x
def mm(A, B): return [[max(A[r][j] + B[j][k] for j in range(len(B))) for k in range(len(B[0]))] for r in range(len(A))]
def ge(A, B, strict=False): return all((a > b or b == NEG) if strict else a >= b for ra, rb in zip(A, B) for a, b in zip(ra, rb))
code = int(sys.argv[1]); cert = json.load(open(sys.argv[2])); S = system(code)
M = {x: [[fix(e) for e in row] for row in m] for x, m in cert["M"].items()}
U = [[[fix(e) for e in u]] for u in cert["u"]]; V = [[fix(e)] for e in cert["v"]]
def word(w, start):
    x = start
    for ch in w: x = mm(x, M[ch])
    return x
D = cert["D"]; I = [[0 if r == k else NEG for k in range(D)] for r in range(D)]
assert all(M[x][0][0] >= 0 for x in M) and all(u[0][0] >= 0 for u in U) and V[0][0] >= 0
for l, r in S['HEAD']: assert ge(word(l, I), word(r, I)), (l, r)
for s, r in S['END']: assert ge(mm(word(s, I), V), mm(word(r, I), V)), (s, r)
for i, b, j, s in S['TICK']: assert ge(word(b, U[i]), word(s, U[j])), (i, b)
for i, j, s in S['TICK_EMPTY']: assert ge(mm(U[i], V), mm(word(s, U[j]), V)), i
free = set()                                                   # locks the search left out: allowed only at phase 0, which is never re-entered
for i, w, j, lab in S['LOCK']:
    if not ge(word(w, U[i]), U[j], strict=lab in cert["strict"]):
        assert S['phases'][i] == (0,) and all(l[2] != i for l in S['LOCK']) and lab not in cert["strict"], (i, w); free.add(lab)
print(f"{code}: {len(free)} once-only phase-0 locks unconstrained; all other of the {len(S['HEAD'])+len(S['END'])+len(S['TICK'])+len(S['TICK_EMPTY'])+len(S['LOCK'])} rule inequalities hold; strict locks {[(S['LOCK'][l][0], S['LOCK'][l][1]) for l in cert['strict']]}")
# replay
from scanner_locks import quiet_set
T = S['T']; quiet = quiet_set(T, 3); ph = S['phases']; nxt = {i: j for i, b, j, s in S['TICK'] if b == '0'}
def val(i, w): return mm(word(w, U[i]), V)[0][0]
bits = int(sys.argv[3]) if len(sys.argv) > 3 else 40; random.seed(3); ns = 0; top = 0
for trial in range(1000):
    n = random.randrange(1, bits + 1); w = ''.join(random.choice('01') for _ in range(n)); i = 0; v = val(i, w); v0 = v; cnt = 0
    for t in range(3 * n + 40):
        fired = True
        while fired:
            fired = False
            for (pi, lw, pj, lab) in S['LOCK']:
                if pi == i and w.startswith(lw):
                    w = w[len(lw):]; i = pj; v2 = val(i, w)
                    if lab in free: v0 = v2; cnt = 0
                    else: assert v2 <= v - (1 if lab in cert["strict"] else 0)
                    v = v2; cnt += lab in cert["strict"]; fired = True; break
        q = ph[i][0]; out = []
        for ch in w: q, o = T[q, int(ch)]; out.append(o)
        while q not in quiet: q, o = T[q, 0]; out.append(o)
        i, w = nxt[i], ''.join(map(str, out[1:])); v2 = val(i, w); assert v2 <= v; v = v2
    assert cnt <= v0; ns += cnt; top = max(top, v0)
print(f"   replay of 1000 runs: value never rises, {ns} strict locks each lower it; largest starting value {top}")
