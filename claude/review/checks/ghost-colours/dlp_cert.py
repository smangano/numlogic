# Turn a feasible dlp.py program into an integer certificate file.
# The LP is solved again with every weight pulled towards 1 (least total |w - 1|) and H = 0, the solution is
# rounded to fractions with a small common denominator, and the result is written as JSON with integer weights.
# Nothing here is trusted: cert_check.py re-checks the file from scratch in integer arithmetic.
# usage: dlp_cert.py START m LANG LOW OUT.json        (LOW as in dlp.py; no reader from above)
import sys, json, collections, numpy as np
from fractions import Fraction
from math import lcm
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import dlp
def name(d):
    # canonical text for a reader state: components joined by '/', a layer state as warm digit followed by states
    return '/'.join(str(c[0]) + ''.join(c[1:]) if isinstance(c, tuple) and c and isinstance(c[-1], str) else
                    ','.join(map(str, c)) if isinstance(c, tuple) else str(c) for c in d)
def solve(start, m, lang, low, B=16):
    legal, M = dlp.language(start, lang)
    nlive, edges, ends, wlive, wedges, wends = dlp.build(start, m, legal, low, '-', M)
    var = {}
    def vid(k):
        if k not in var: var[k] = len(var)
        return var[k]
    rows = []; cols = []; vals = []; rhs = []
    def add(terms, b):
        r = len(rhs)
        for k, v in terms.items():
            if v: rows.append(r); cols.append(vid(k)); vals.append(v)
        rhs.append(b)
    for (u, v, terms) in edges:
        t = collections.Counter({('w', k): c for k, c in terms.items()}); t[('h', u)] += 1; t[('h', v)] -= 1; add(t, 0)
    for (u, terms) in ends:
        t = collections.Counter({('w', k): c for k, c in terms.items()}); t[('h', u)] += 1; add(t, 0)
    for (a, b, win) in wedges:
        t = collections.Counter(); t[('g', b)] += 1; t[('g', a)] -= 1; t[('w', win)] -= 1; add(t, -1)
    for (a, win) in wends:
        t = collections.Counter(); t[('g', a)] -= 1; t[('w', win)] -= 1; add(t, 0)
    wkeys = [k for k in var if k[0] == 'w']
    for k in wkeys:                                   # t >= |w - 1|
        t = collections.Counter(); t[k] += 1; t[('t', k[1])] -= 1; add(t, 1)
        t = collections.Counter(); t[k] -= 1; t[('t', k[1])] -= 1; add(t, -1)
    nv = len(var); A = coo_matrix((vals, (rows, cols)), shape=(len(rhs), nv)).tocsr()
    bounds = []; cost = np.zeros(nv)
    for k, j in sorted(var.items(), key=lambda kv: kv[1]):
        if k[0] == 'w': bounds.append((-B, B))
        elif k[0] in 'hg': bounds.append((0, 0) if k[1] == 0 else (None, None))
        else: bounds.append((0, None)); cost[j] = 1
    res = linprog(cost, A_ub=A, b_ub=np.array(rhs, dtype=float), bounds=bounds, method='highs-ds')
    if res.status != 0: return None
    return {k[1]: res.x[j] for k, j in var.items() if k[0] == 'w'}, legal, M
if __name__ == '__main__':
    start, m, lang, low, out = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4], sys.argv[5]
    r = solve(start, m, lang, low)
    if r is None: raise SystemExit('LP infeasible with H = 0')
    w, legal, M = r
    fr = {k: Fraction(v).limit_denominator(5040) for k, v in w.items()}
    err = max(abs(float(fr[k]) - w[k]) for k in w)
    den = 1
    for f in fr.values(): den = lcm(den, f.denominator)
    # coloured windows: o = zero of the seed ('.' in the other scripts), 0 = zero written later (':'), 1 = one
    FAC = {int(k): sorted(v.replace('.', 'o').replace(':', '0') for v in vs)
           for k, vs in json.load(open(f'fac_{start}.json')).items() if int(k) <= M}
    if lang == 'all':                      # no restriction: every window of length 1 and 2 is allowed, K = all tapes
        M = 2; cells = 'o01'
        FAC = {1: sorted('^$' + cells), 2: sorted(['^$'] + ['^' + c for c in cells] + [c + '$' for c in cells] + [a + c for a in cells for c in cells])}
    cert = {'machine': {'A': 13815, 'C': 40374}[start], 'start': start, 'window': m, 'language_window': M, 'reader': low,
            'scale': den, 'coloured_windows': {str(k): v for k, v in FAC.items()},
            'weights': sorted([name(k[0]), k[2].replace('.', '0'), int(f * den)] for k, f in fr.items())}
    json.dump(cert, open(out, 'w'), indent=0)
    vals = collections.Counter(int(f * den) for f in fr.values())
    print(f"start {start} window {m} language {lang} reader [{low}]: {len(fr)} weights, common denominator {den}, rounding error {err:.2e},",
          f"weights from {min(vals)} to {max(vals)}, {vals[den]} equal to the scale; written to {out}")
