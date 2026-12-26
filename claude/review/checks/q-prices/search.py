"""Search for the certificates that verify.py checks (needs numpy and scipy; verify.py needs neither).
usage: python3 -B claude/review/checks/q-prices/search.py NMAX real|start B [B ...] [--tries T] [--seed S] [--fewest] [--periods K]
  NMAX   take the successful periods of all real inputs with up to NMAX bits (one input per column word)
  real   the price is assumed bounded below on all real words; start: only on real words that start a successful period
  B      loop families, inputs B * 2^N (verify.family proves that each repeats a closed walk of the reader without limit)
Solves the linear program "weights >= 0 on periods and loops, sum over periods 1, balance 0" and prints an exact
integer certificate in verify.py's format: a vertex of the program, solved again in rational arithmetic on its support.
--periods K asks the price to fall only over K consecutive successful periods (image M^K).
--fewest instead asks an integer program (weights at most 30, 25 s limit) for the fewest periods.
Examples (each well under a minute):
  python3 -B claude/review/checks/q-prices/search.py 28 real 4032 960 1301 --fewest
  python3 -B claude/review/checks/q-prices/search.py 31 start 13576 --seed 2"""
import sys, math, random, time
from collections import Counter
from fractions import Fraction
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from verify import A, extend, period, items, family

def real_periods(nmax, K=1):
    """(n, x, word, image) for one input x of each column word of width n whose word has K successful periods"""
    cols, out = {(): 0}, []
    for n in range(1, nmax + 1):
        new, top = {}, {}
        for w, x in cols.items():
            for b in (0, 1):
                y = extend(w, b); z = x | b << (n - 1)
                new.setdefault(y, z)
                if b: top.setdefault(y, z)
        cols = new
        for y, x in top.items():
            if y[0] == A:
                w = y[1:] + (A,); image = w
                for _ in range(K):
                    image = period(image)
                    if image is None: break
                if image is not None: out.append((n, x, w, image))
    return out

def exact_vertex(Acols, m, cols):
    """nonnegative rational solution on the given columns of [A; ones on periods] y = [0; 1], or None"""
    rows = [[Fraction(int(Acols[i, j])) for j in cols] + [Fraction(0)] for i in range(Acols.shape[0])]
    rows.append([Fraction(int(j < m)) for j in cols] + [Fraction(1)])
    rows = [r for r in rows if any(r)]
    piv, r = [], 0
    for c in range(len(cols)):
        p = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if p is None: continue
        rows[r], rows[p] = rows[p], rows[r]; f = rows[r][c]; rows[r] = [v / f for v in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                g = rows[i][c]; rows[i] = [a - g * b for a, b in zip(rows[i], rows[r])]
        piv.append(c); r += 1
    if any(all(v == 0 for v in row[:-1]) and row[-1] != 0 for row in rows): return None
    y = [Fraction(0)] * len(cols)
    for i, c in enumerate(piv): y[c] = rows[i][-1]
    return y if all(v >= 0 for v in y) else None

if __name__ == "__main__":
    args = sys.argv[1:]
    tries = int(args[args.index("--tries") + 1]) if "--tries" in args else 40
    random.seed(int(args[args.index("--seed") + 1]) if "--seed" in args else 0)
    pos = [a for i, a in enumerate(args) if not a.startswith("--") and (i == 0 or not args[i - 1].startswith("--"))]
    nmax, domain, fams = int(pos[0]), pos[1], [int(b) for b in pos[2:]]
    t0 = time.time()
    K = int(args[args.index("--periods") + 1]) if "--periods" in args else 1
    P = real_periods(nmax, K)
    print("real successful periods by width:", dict(sorted(Counter(p[0] for p in P).items())), " total", len(P))
    D = []
    for n, x, w, image in P:
        d = Counter(items(image)[0]); d.subtract(Counter(items(w)[0])); D.append({e: c for e, c in d.items() if c})
    loops = [family(b, domain == "start")[0] for b in fams]
    keys = sorted({e for d in D for e in d} | {e for c in loops for e in c}, key=repr); idx = {e: i for i, e in enumerate(keys)}
    m, q = len(P), len(loops)
    M = sp.lil_matrix((len(keys), m + q), dtype=np.int64)
    for j, d in enumerate(D):
        for e, c in d.items(): M[idx[e], j] = c
    for j, c in enumerate(loops):
        for e, v in c.items(): M[idx[e], m + j] = -v
    M = M.tocsr()
    Aeq = sp.vstack([M, sp.csr_matrix(np.concatenate([np.ones(m), np.zeros(q)]).reshape(1, -1))]).tocsr()
    beq = np.zeros(len(keys) + 1); beq[-1] = 1
    if "--fewest" in args:
        W = 30; ones = sp.csr_matrix(np.concatenate([np.ones(m), np.zeros(q), np.zeros(m)]).reshape(1, -1))
        bal = sp.hstack([M, sp.csr_matrix((len(keys), m))]).tocsr()
        link = sp.hstack([sp.identity(m), sp.csr_matrix((m, q)), -W * sp.identity(m)]).tocsr()
        res = milp(c=np.concatenate([np.zeros(m + q), np.ones(m)]), integrality=np.ones(2 * m + q),
                   constraints=[LinearConstraint(bal, 0, 0), LinearConstraint(link, -np.inf, 0), LinearConstraint(ones, 1, np.inf)],
                   bounds=Bounds(np.zeros(2 * m + q), np.concatenate([np.full(m + q, W), np.ones(m)])), options={"time_limit": 25})
        if res.x is None: print("integer program:", res.message); sys.exit(1)
        Y = np.round(res.x[:m + q]).astype(np.int64); assert not np.any(M @ Y)
        print("integer program: %s; %d periods  (%.0f s)" % (res.message, int(np.count_nonzero(Y[:m])), time.time() - t0))
        print("periods=[" + ", ".join("(%d, %d)" % (Y[j], P[j][1]) for j in range(m) if Y[j]) + "],")
        print("loops=[" + ", ".join("(%d, %d)" % (Y[m + j], fams[j]) for j in range(q) if Y[m + j]) + "])")
        sys.exit(0)
    best = None
    for t in range(tries):
        cost = np.array([random.random() * len(P[j][2]) if j < m else 0.01 * random.random() for j in range(m + q)])
        r = linprog(cost, A_eq=Aeq, b_eq=beq, bounds=[(0, None)] * (m + q), method="highs-ds")
        if r.status == 2:
            print("no obstruction with these periods and loops"); sys.exit(0)
        if r.status != 0: print(r.message); sys.exit(1)
        support = [j for j in range(m + q) if r.x[j] > 1e-9]
        y = exact_vertex(M, m, support)
        if y is not None and (best is None or len(support) < len(best[0])): best = (support, y)
    support, y = best
    den = 1
    for v in y: den = den * v.denominator // math.gcd(den, v.denominator)
    Y = [int(v * den) for v in y]; g = 0
    for v in Y: g = math.gcd(g, v)
    Y = [v // g for v in Y]
    print("obstruction exists; smallest support found in %d tries: %d columns  (%.0f s)" % (tries, len(support), time.time() - t0))
    print("periods=[" + ", ".join("(%d, %d)" % (v, P[j][1]) for j, v in zip(support, Y) if j < m) + "],")
    print("loops=[" + ", ".join("(%d, %d)" % (v, fams[j - m]) for j, v in zip(support, Y) if j >= m) + "])")
