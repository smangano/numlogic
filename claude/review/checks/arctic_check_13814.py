"""Independent check of a max-plus certificate: rule inequalities in pure Python, then real orbits.

Usage (from the repository root): python3 claude/review/checks/arctic_check_13814.py claude/review/checks/arctic_cert_13814.json [N]
   (N = check every remainder below 2^N at every phase along its whole orbit)
"""
import sys, json, itertools
sys.path.insert(0, "claude/review/checks")
from srs_13814 import HEAD, END, TICK, TICK_EMPTY, LOCK, F, Q, V, W, LONG, word
NEG = None
def add(a, b): return None if a is None or b is None else a + b
def mx(a, b): return b if a is None else a if b is None else max(a, b)
def ge(a, b): return b is None or (a is not None and a >= b)
def gt(a, b): return b is None or (a is not None and a > b)
def mm(A, B):
    D = len(A); out = [[None]*D for _ in range(D)]
    for r in range(D):
        for k in range(D):
            acc = None
            for j in range(D): acc = mx(acc, add(A[r][j], B[j][k]))
            out[r][k] = acc
    return out
def rm(u, A):
    D = len(u); return [ (lambda k: __import__('functools').reduce(mx, [add(u[j], A[j][k]) for j in range(D)], None))(k) for k in range(D)]
def mv(A, v):
    D = len(v); return [ __import__('functools').reduce(mx, [add(A[r][j], v[j]) for j in range(D)], None) for r in range(D)]
def dot(u, v): return __import__('functools').reduce(mx, [add(a, b) for a, b in zip(u, v)], None)

def check_rules(cert, locks_weak, locks_strict):
    M, U, Vv = cert["M"], cert["u"], cert["v"]; D = cert["D"]
    ok = True
    for x in M: ok &= M[x][0][0] is not None
    ok &= all(U[i][0] is not None for i in range(6)) and Vv[0] is not None
    for l, r in HEAD:
        a, b = mm(M[l[0]], M[l[1]]), mm(M[r[0]], M[r[1]])
        ok &= all(ge(a[i][j], b[i][j]) for i in range(D) for j in range(D))
    for s, r in END:
        a = mv(M[s], Vv); b = Vv
        for ch in reversed(r): b = mv(M[ch], b)
        ok &= all(ge(a[i], b[i]) for i in range(D))
    for i, b, j, s in TICK:
        ok &= all(ge(x, y) for x, y in zip(rm(U[i], M[b]), rm(U[j], M[s])))
    for i, j, s in TICK_EMPTY:
        ok &= ge(dot(U[i], Vv), dot(rm(U[j], M[s]), Vv))
    strict = []
    for (i, w, j, lab) in LOCK:
        if (i, lab) not in locks_weak and (i, lab) not in locks_strict: continue
        a = U[i]
        for ch in w: a = rm(a, M[ch])
        ok &= all(ge(x, y) for x, y in zip(a, U[j]))
        if all(gt(x, y) for x, y in zip(a, U[j])): strict.append((i, lab))
        elif (i, lab) in locks_strict: ok = False
    return ok, strict

def phi(cert, i, u):
    M, U, Vv = cert["M"], cert["u"], cert["v"]
    a = U[i]
    for ch in word(u): a = rm(a, M[ch])
    return dot(a, Vv)

if __name__ == "__main__":
    cert = json.load(open(sys.argv[1])); N = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    removed = set(map(tuple, cert.get("removed", [])))
    strict_claim = set(map(tuple, cert["strict"]))
    weak = {(i, lab) for (i, w, j, lab) in LOCK} - removed - strict_claim
    ok, strict = check_rules(cert, weak, strict_claim)
    print("rule inequalities hold:", ok, "| strict lock rules:", strict)
    m0v = mv(cert["M"]["0"], cert["v"])
    print("high zeros do not change the value (M_0 (x) v = v):", m0v == cert["v"])
    # real orbits: Phi never rises on a tick, and drops by >= 1 at each strict lock; locks taken greedily
    worst = 0; total_locks = 0; bad = 0; maxphi = 0; maxratio = 0.0
    for u0 in range(1 << N):
        for i0 in range(6):
            i, u = i0, u0; p = phi(cert, i, u); p0 = p; cnt = 0
            for t in range(40 * N + 400):
                moved = True
                while moved:
                    moved = False
                    for row, sh, lab in ((V, 2, 'V'), (W, 3, 'W')):
                        if u % 32 == row[i]:
                            j, u2 = (i + sh) % 6, u // 32; p2 = phi(cert, j, u2)
                            if (i, lab) in strict_claim:
                                if not p2 <= p - 1: bad += 1
                                cnt += 1
                            elif (i, lab) in removed: pass
                            else:
                                if not p2 <= p: bad += 1
                            i, u, p = j, u2, p2; moved = True
                if u in (0, 1, LONG[i]): break
                j, u2 = (i + 1) % 6, F(u ^ Q[i]); p2 = phi(cert, j, u2)
                if not p2 <= p: bad += 1
                i, u, p = j, u2, p2
            else:
                print("no ending", i0, u0)
            total_locks += cnt; worst = max(worst, cnt); maxphi = max(maxphi, p0)
    print(f"all remainders below 2^{N} at 6 phases: violations {bad}, most strict locks on one orbit {worst}, largest starting Phi {maxphi}")
