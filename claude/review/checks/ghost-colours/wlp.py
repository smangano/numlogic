# Exact LP: is there a weighted-window count on coloured tapes that never rises under the scanner?
#
#   E(x) = sum of w[i mod p, q_i, window] over the length-m windows of  ^^..^ x $  ending at cell i (and one at the end marker),
#          q_i = scanner state in which cell i is read at the next tick (used only when g = 1).
# Conditions, for EVERY coloured tape x of the chosen language (not a sample):
#   (1) E(F x) <= E(x)                 F = one tick of the scanner with ghost colours
#   (2) E(x)  >= width(x) - H
# If the language is closed under F and holds all plain seeds, (1) and (2) give width(F^t x) <= E(x) + H for all t.
# Method.  Reading x low cell first, E(F x) - E(x) is a path weight in a finite graph (scanner state, last m-1 input cells,
# last m-1 output cells, one pending output, clock, state of the next scan).  "Every path has weight <= 0" is expressed with
# potentials h on the nodes, and (2) with potentials g on the window automaton.  Everything is linear in (w, h, g, H).
# A feasible LP is a certificate (to be re-checked in exact arithmetic).  Infeasible means: no count of this shape exists.
# usage: wlp.py START K RULE m p g [all | inv<M>]
#   START A (13815) or C (40374);  K colours;  RULE 6K digits as in ghost.cpp, index (q*2+b)*K+colour;  hand rule = 001100000100
#   inv<M>: only tapes whose windows of length M all occur in reachable tapes (fac_<START>.json, hand rule, M <= m)
import collections, numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from ucore import T
ZERO = '.:;'; ONE = '1IJ'
def build(start, K, RULE, m, p, g, legal=None, lowlang=True):
    SYMS = ZERO[:K] + ONE[:K]; PAD = ZERO[0]
    if legal is None: legal = lambda win: True
    def scan(q, ch):
        b = 1 if ch in ONE else 0; c = (ONE if b else ZERO).index(ch)
        q2, o = T[q, b]
        return q2, (ONE if o else ZERO)[int(RULE[('ABC'.index(q) * 2 + b) * K + c])]
    def nxt(q, ch): return T[q, 1 if ch in ONE else 0][0]
    def st(q): return q if g else '-'
    init = (start, '^' * (m - 1), '^' * (m - 1), None, 0, 0, start, None)
    nodes = {init: 0}; order = [init]; edges = []; ends = []
    def endterms(u):
        q, inw, outw, pend, k0, n, q2 = u
        if not legal(inw + '$'): return None
        if inw and inw[-1] != '^' and inw[-1] not in ONE: return None
        terms = collections.Counter(); terms[(n % p, st(q), inw + '$')] -= 1
        j = (n - 1 - (1 if pend is not None else 0)) % p
        L = [pend] if pend is not None else []
        qq, kk = q, k0
        while qq != 'C':
            qq, y = scan(qq, PAD)
            if kk: L.append(y)
            kk = 1
        while L and L[-1] not in ONE: L.pop()
        o = outw
        if not k0: j = 0
        for y in L:
            terms[(j % p, st(q2), o + y)] += 1; o = (o + y)[1:] if m > 1 else ''; j += 1; q2 = nxt(q2, y)
        terms[(j % p, st(q2), o + '$')] += 1
        return terms
    i = 0
    while i < len(order):
        u = order[i]; i += 1
        q, inw, outw, pend, k0, n, qb, _ = u
        for ch in SYMS:
            if not legal(inw + ch): continue
            terms = collections.Counter(); terms[(n % p, st(q), inw + ch)] -= 1
            o2 = outw; qb2 = qb
            if pend is not None:
                terms[((n - 2) % p, st(qb), outw + pend)] += 1; o2 = (outw + pend)[1:] if m > 1 else ''; qb2 = nxt(qb, pend)
            q2, y = scan(q, ch)
            v = (q2, (inw + ch)[1:] if m > 1 else '', o2, y if k0 else None, 1, (n + 1) % p, qb2, (ch in ONE) if m == 1 else None)
            if v not in nodes: nodes[v] = len(order); order.append(v)
            edges.append((nodes[u], nodes[v], terms))
    for u in order:
        # for m == 1 the node carries whether the last cell read was a one
        if m == 1 and u[7] is False: continue
        t = endterms(u[:7])
        if t is not None: ends.append((nodes[u], t))
    wi = ('^' * (m - 1), 0, start, None)
    wnodes = {wi: 0}; worder = [wi]; wedges = []; wends = []
    i = 0
    while i < len(worder):
        a, n, q, last1 = worder[i]; i += 1
        for ch in SYMS:
            if not legal(a + ch): continue
            b = ((a + ch)[1:] if m > 1 else '', (n + 1) % p, nxt(q, ch), (ch in ONE) if m == 1 else None)
            if b not in wnodes: wnodes[b] = len(worder); worder.append(b)
            wedges.append((wnodes[(a, n, q, last1)], wnodes[b], (n % p, st(q), a + ch)))
        okend = (a[-1] == '^' or a[-1] in ONE) if m > 1 else (last1 is not False)
        if legal(a + '$') and okend: wends.append((wnodes[(a, n, q, last1)], (n % p, st(q), a + '$')))
    return order, edges, ends, worder, wedges, wends
def feasible(start, K, RULE, m, p, g, legal=None, wmax=64, Hmax=None, verbose=False):
    order, edges, ends, worder, wedges, wends = build(start, K, RULE, m, p, g, legal)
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
        t = collections.Counter(); t[('g', a)] -= 1; t[('w', win)] -= 1; t[('H',)] -= 1; add(t, 0)
    vid(('H',))
    nv = len(var); A = coo_matrix((vals, (rows, cols)), shape=(len(rhs), nv)).tocsr()
    bounds = []; cost = np.zeros(nv)
    for k, j in sorted(var.items(), key=lambda kv: kv[1]):
        if k[0] == 'w': bounds.append((-wmax, wmax)); cost[j] = 1e-3
        elif k[0] in 'hg': bounds.append((0, 0) if k[1] == 0 else (None, None))
        else: bounds.append((0, Hmax)); cost[j] = 1
    if verbose: print(f"  {len(order)} product nodes, {len(edges)} edges, {len(ends)} ends, {len(worder)} window nodes; LP {len(rhs)} x {nv}", flush=True)
    res = linprog(cost, A_ub=A, b_ub=np.array(rhs, dtype=float), bounds=bounds, method='highs')
    if res.status != 0: return False, None, None
    sol = {k: res.x[j] for k, j in var.items()}
    return True, sol[('H',)], {k[1]: v for k, v in sol.items() if k[0] == 'w'}
if __name__ == '__main__':
    import sys, time
    import json
    start, K, RULE, m, p, g = sys.argv[1], int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
    lang = sys.argv[7] if len(sys.argv) > 7 else 'all'; legal = None
    if lang != 'all':
        M = int(lang[3:]); assert M <= m and K == 2 and RULE == '001100000100'
        FAC = {int(k): set(v) for k, v in json.load(open(f'fac_{start}.json')).items()}
        def legal(win):
            if 'I' in win: return False
            v = win[-M:]
            if v.startswith('^'): v = '^' + v.lstrip('^')
            return v in FAC[len(v)]
    t0 = time.time(); ok, H, w = feasible(start, K, RULE, m, p, g, legal, verbose=True)
    print(f"start {start} K={K} rule {RULE} window {m} clock {p} state {g}, language {lang}:", ("FEASIBLE H=%.3f" % H) if ok else "infeasible", f"({time.time()-t0:.1f}s)")
