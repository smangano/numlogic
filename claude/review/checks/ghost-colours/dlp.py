# Exact LP for counts that read the tape with finite memory ("annotated-window counts"), plain machine.
#
#   E(x) = sum over cells i of  w[a_i, b_i, window of the last m cells ending at i]   (+ one term at the end marker)
#          a_i = state of a deterministic reader that has read the cells BELOW i (low cell first)
#          b_i = state of a deterministic reader that has read the cells ABOVE i (top cell first)
# Conditions, for EVERY tape x of the chosen language (not a sample):
#   (1) E(F x) <= E(x)        F = one tick of the scanner (13815 starts in A, 40374 in C), first output dropped
#   (2) E(x)  >= width(x) - H
# wlp.py is the special case "a = position clock and scanner state, no reader from above".  Here the readers are free:
# running parity of the ones below or above a cell (the two Gray-code decodings), run lengths mod k, counts mod k,
# several scanner layers (the state in which a cell is read at each of the next g ticks), and products of these.
# Method: reading x low cell first, E(F x) - E(x) is the weight of the unique accepting path of a finite graph.  The
# reader from above is guessed cell by cell (one consistent guess per tape), and the graph is trimmed to nodes that can
# still reach an accepting end, so "every accepting path has weight <= 0" is exactly "potentials exist".  Everything is
# linear in the weights, the potentials and H.  Feasible = certificate (re-check in exact arithmetic); infeasible = no
# count of this shape exists.  The verdicts are HiGHS floating point.
# usage: dlp.py START m LANG LOW TOP
#   LANG  all | k<M>  (k<M>: tapes without plain zeros whose windows of length M all occur in reachable tapes,
#                      from fac_<START>.json; closed under the tick, and every orbit enters it)
#   LOW   '-' or components joined by '+':  clockP  layG  onesK  zerosK  runK  zrunK  prunK
#   TOP   '-' or components joined by '+':  onesK  zerosK  clockP  runK
#   START may also be a machine code such as 23649 (that scanner, started in its state 0; LANG must then be all)
import collections, sys, time, json, numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from ucore import T
SYMS = '.1'
TAB = dict(T)                      # the pair's scanner; --code N replaces it by another 3-state scanner (start state 0)
def use_code(code):
    TAB.clear()
    for q in range(3):
        for b in range(2):
            v = code % 6; code //= 6; TAB[q, b] = (v // 2, v & 1)
def scan(q, ch):
    q2, o = TAB[q, 1 if ch == '1' else 0]
    return q2, '1' if o else '.'
def quiet(q): return TAB[q, 0] == (q, 0)
def component(name, start):
    kind = name.rstrip('0123456789'); k = int(name[len(kind):])
    if kind == 'clock': return 0, lambda d, ch: (d + 1) % k
    if kind == 'ones':  return 0, lambda d, ch: (d + (ch == '1')) % k
    if kind == 'zeros': return 0, lambda d, ch: (d + (ch != '1')) % k
    if kind == 'run':   return 0, lambda d, ch: (d + 1) % k if ch == '1' else 0
    if kind == 'zrun':  return 0, lambda d, ch: (d + 1) % k if ch != '1' else 0
    if kind == 'prun':  return (0, 0), lambda d, ch: ((d[0] + 1) % k, d[1]) if ch == '1' else (0, d[0])
    if kind == 'lay':
        g = k
        def step(d, ch):
            warm = d[0]; s = list(d[1:]); y = ch
            for j in range(g):
                if warm < j: break
                s[j], y2 = scan(s[j], y)
                if warm == j: break          # the first output of a layer is dropped
                y = y2
            return (min(warm + 1, g),) + tuple(s)
        return (0,) + (start,) * g, step
    raise SystemExit('unknown component ' + name)
def reader(spec, start):
    if spec == '-': return (), (lambda d, ch: ())
    comps = [component(c, start) for c in spec.split('+')]
    return tuple(c[0] for c in comps), (lambda d, ch: tuple(c[1](x, ch) for c, x in zip(comps, d)))
def states_of(d0, step):
    seen = {d0}; todo = [d0]
    while todo:
        d = todo.pop()
        for ch in SYMS:
            e = step(d, ch)
            if e not in seen: seen.add(e); todo.append(e)
    return sorted(seen, key=repr)
def build(start, m, legal, low, top, hist=None):
    # hist = number of cells of x the product remembers: the window length of the language if that is longer than m
    hist = max(m, hist or m)
    d0, dstep = reader(low, start); r0, rstep = reader(top, start); RS = states_of(r0, rstep)
    pre = {(r, ch): [s for s in RS if rstep(s, ch) == r] for r in RS for ch in SYMS}
    def guesses(carried, ch): return RS if carried is None else pre[carried, ch]
    sh = (lambda w, ch: (w + ch)[1:]) if m > 1 else (lambda w, ch: '')
    shin = (lambda w, ch: (w + ch)[1:]) if hist > 1 else (lambda w, ch: '')
    key = lambda w, ch: (w + ch)[-m:]
    init = (start, '^' * (hist - 1), d0, None, '^' * (m - 1), d0, None, None, 0, None)
    nodes = {init: 0}; order = [init]; edges = []; ends = []
    def endterms(u):
        q, inw, din, rin, outw, dout, rout, pend, k0, last1 = u
        if not legal(inw + '$') or last1 is False: return None
        if rin is not None and rin != r0: return None
        terms = collections.Counter(); terms[(din, r0, key(inw, '$'))] -= 1
        L = [pend] if pend is not None else []
        qq, kk = q, k0; steps = 0
        while not quiet(qq):
            qq, y = scan(qq, '.')
            if kk: L.append(y)
            kk = 1; steps += 1
            if steps > 12: raise SystemExit('the scanner does not fall silent on zeros')
        while L and L[-1] != '1': L.pop()
        rs = [r0] * (len(L) + 1)                      # rs[j] = reader-from-above state at L[j]; rs[len(L)] at the marker
        for j in range(len(L) - 1, -1, -1):
            rs[j] = r0 if j == len(L) - 1 else rstep(rs[j + 1], L[j + 1])
        below = rstep(rs[0], L[0]) if L else r0       # what the last finalized output cell must have been given
        if rout is not None and rout != below: return None
        o = outw; d = dout
        for j, y in enumerate(L):
            terms[(d, rs[j], o + y)] += 1; o = sh(o, y); d = dstep(d, y)
        terms[(d, r0, o + '$')] += 1
        return terms
    i = 0
    while i < len(order):
        u = order[i]; i += 1
        q, inw, din, rin, outw, dout, rout, pend, k0, last1 = u
        for ch in SYMS:
            if not legal(inw + ch): continue
            q2, y = scan(q, ch)
            for r in guesses(rin, ch):
                outs = [(None, outw, dout, rout)] if pend is None else \
                       [(rr, sh(outw, pend), dstep(dout, pend), rr) for rr in guesses(rout, pend)]
                for rr, o2, d2, rout2 in outs:
                    terms = collections.Counter(); terms[(din, r, key(inw, ch))] -= 1
                    if pend is not None: terms[(dout, rr, outw + pend)] += 1
                    v = (q2, shin(inw, ch), dstep(din, ch), r, o2, d2, rout2, y if k0 else None, 1, ch == '1')
                    if v not in nodes: nodes[v] = len(order); order.append(v)
                    edges.append((nodes[u], nodes[v], terms))
    for u in order:
        t = endterms(u)
        if t is not None: ends.append((nodes[u], t))
    edges, ends, nlive = trim(len(order), edges, ends)
    wi = ('^' * (hist - 1), d0, None, None)
    wnodes = {wi: 0}; worder = [wi]; wedges = []; wends = []
    i = 0
    while i < len(worder):
        u = worder[i]; i += 1
        a, d, rc, last1 = u
        for ch in SYMS:
            if not legal(a + ch): continue
            for r in guesses(rc, ch):
                v = (shin(a, ch), dstep(d, ch), r, ch == '1')
                if v not in wnodes: wnodes[v] = len(worder); worder.append(v)
                wedges.append((wnodes[u], wnodes[v], (d, r, key(a, ch))))
        if legal(a + '$') and last1 is not False and (rc is None or rc == r0): wends.append((wnodes[u], (d, r0, key(a, '$'))))
    wedges, wends, wlive = trim(len(worder), wedges, wends)
    return nlive, edges, ends, wlive, wedges, wends
def trim(n, edges, ends):
    back = collections.defaultdict(list)
    for (u, v, t) in edges: back[v].append(u)
    live = set(u for u, t in ends); todo = list(live)
    while todo:
        v = todo.pop()
        for u in back[v]:
            if u not in live: live.add(u); todo.append(u)
    return [e for e in edges if e[0] in live and e[1] in live], ends, len(live)
def feasible(start, m, legal, low, top, wmax=64, verbose=False, keep=None, hist=None):
    nlive, edges, ends, wlive, wedges, wends = build(start, m, legal, low, top, hist)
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
    bounds = []; cost = np.zeros(nv); nw = 0
    for k, j in sorted(var.items(), key=lambda kv: kv[1]):
        if k[0] == 'w': bounds.append((-wmax, wmax)); cost[j] = 1e-3; nw += 1
        elif k[0] in 'hg': bounds.append((0, 0) if k[1] == 0 else (None, None))
        else: bounds.append((0, None)); cost[j] = 1
    if verbose: print(f"  {nlive} live product nodes, {len(edges)} edges, {len(ends)} ends, {wlive} reader nodes, {nw} weights; LP {len(rhs)} x {nv}", flush=True)
    res = linprog(cost, A_ub=A, b_ub=np.array(rhs, dtype=float), bounds=bounds, method='highs')
    if res.status != 0: return False, None, None
    sol = {k: res.x[j] for k, j in var.items()}
    if keep is not None: keep.update(sol)
    return True, sol[('H',)], {k[1]: v for k, v in sol.items() if k[0] == 'w'}
def language(start, lang):
    if lang == 'all': return (lambda win: True), 1
    M = int(lang[1:])
    FAC = {int(k): set(v.replace(':', '.') for v in vs if '.' not in v) for k, vs in json.load(open(f'fac_{start}.json')).items()}
    def legal(win):
        v = win[-M:]
        if v.startswith('^'): v = '^' + v.lstrip('^')
        return v in FAC[len(v)]
    return legal, M
if __name__ == '__main__':
    start, m, lang, low, top = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4], sys.argv[5]
    name = start
    if start.isdigit(): use_code(int(start)); start = 0; assert lang == 'all'
    legal, M = language(start, lang)
    t0 = time.time(); ok, H, w = feasible(start, m, legal, low, top, verbose=True, hist=M)
    print(f"start {name} window {m} language {lang} below [{low}] above [{top}]:", ("FEASIBLE H=%.3f" % H) if ok else "infeasible", f"({time.time()-t0:.1f}s)")
