#!/usr/bin/env python3
# Independent checker for a bounded-width certificate of the scanner pair 13815 (start A) / 40374 (start C).
# It shares no code with dlp.py or closure.py, uses integers only, and needs nothing but the certificate file.
#
# The certificate holds
#   coloured_windows  windows of length <= M of '^' + tape + '$' over  o (zero of the seed), 0 (zero written later), 1
#   window m, reader, weights   the count  E(x) = sum over cells i of W[reader state before cell i, last m symbols]
#                               plus one term at the end marker, on tapes over 0, 1
#   scale S                     the claim is  E(x) >= S * width(x)
# What is checked, for tapes of EVERY length (finite graphs, Bellman-Ford in integers):
#   A1  every tape over o, 1 (every seed) has all its windows in the list
#   A2  the list is closed under one coloured tick: zeros of the seed are only ever copied in place (state C reading
#       a zero), every zero the scanner creates (state A reading a one) is written as 0.  So every tape of every orbit has
#       its windows in the list, and K = "windows in the list, no o" contains every tape without seed zeros.
#   C0  K is closed under a tick (follows from A2, checked again on the plain product)
#   C1  E(F x) <= E(x) for every x in K
#   C2  E(x) >= S * width(x) for every x in K
# and, by brute force on every tape of K up to a given width, the same statements computed directly from the
# definitions (a different way of computing the reader states), and that the path of each tape in the graph has
# exactly the weight E(F x) - E(x).  It also compares the hard-coded table with the machine code, and replays the two
# paper steps and the conclusion on every seed up to width 12.
# Not checked here (two short arguments on paper, see the board entry): a zero of the seed at cell j after t ticks was
# at cell j + t of the seed, so none is left after width-many ticks; a bounded orbit of a deterministic map repeats.
# usage: cert_check.py CERT.json [WIDTH for the brute force, default 20]
import sys, json, collections

TABLE = {('A', '0'): ('B', '1'), ('A', '1'): ('C', '0'), ('B', '0'): ('C', '1'),
         ('B', '1'): ('B', '1'), ('C', '0'): ('C', '0'), ('C', '1'): ('A', '1')}

def tick(start, x):
    """One tick on a tape over 0, 1 (low cell first, top cell 1, or empty)."""
    q = start; out = []
    for c in x:
        q, o = TABLE[q, c]; out.append(o)
    while q != 'C':
        q, o = TABLE[q, '0']; out.append(o)
    return ''.join(out[1:]).rstrip('0')

def coloured_cell(q, c):
    """Coloured scanner on one cell c in 'o01'; returns (next state, written symbol)."""
    q2, o = TABLE[q, '1' if c == '1' else '0']
    if o == '1': return q2, '1'
    if q == 'A': return q2, '0'          # A read a one and wrote a zero: a zero written later
    return q2, c                          # C read a zero and copies it as it is

def coloured_tick(start, x):
    q = start; out = []
    for c in x:
        q, s = coloured_cell(q, c); out.append(s)
    while q != 'C':
        q, s = coloured_cell(q, 'o'); out.append(s)
    return ''.join(out[1:]).rstrip('o0')

class Fail(Exception): pass

def make_legal(windows, M):
    sets = {int(k): set(v) for k, v in windows.items()}
    def legal(s):
        v = s[-M:]
        if v.startswith('^'): v = '^' + v.lstrip('^')
        return v in sets.get(len(v), ())
    return legal

# ---------- readers (the finite memory the weights may look at) ----------
def make_reader(spec, start):
    comps = spec.split('+')
    for c in comps:
        if not (c[:5] == 'clock' or c[:3] == 'lay' or c[:3] == 'run'): raise Fail('unknown reader ' + c)
    def init():
        return tuple((0,) + (start,) * int(c[3:]) if c[:3] == 'lay' else 0 for c in comps)
    def one(c, s, sym):
        if c[:5] == 'clock': return (s + 1) % int(c[5:])
        if c[:3] == 'run': return (s + 1) % int(c[3:]) if sym == '1' else 0
        warm = s[0]; qs = list(s[1:]); wire = sym
        for j in range(len(qs)):
            if warm < j: break
            qs[j], out = TABLE[qs[j], wire]
            if warm == j: break            # the first output of a layer is dropped
            wire = out
        return (min(warm + 1, len(qs)),) + tuple(qs)
    def step(state, sym): return tuple(one(c, s, sym) for c, s in zip(comps, state))
    def name(state): return '/'.join(str(s[0]) + ''.join(s[1:]) if isinstance(s, tuple) else str(s) for s in state)
    return init, step, name, comps

def names_direct(x, start, comps):
    """Reader state names before each cell of x and at the end marker, computed tape by tape (not cell by cell)."""
    n = len(x); cols = []
    for c in comps:
        if c[:5] == 'clock': cols.append([str(i % int(c[5:])) for i in range(n + 1)])
        elif c[:3] == 'run':
            k = int(c[3:]); r = 0; col = []
            for i in range(n + 1):
                col.append(str(r))
                if i < n: r = (r + 1) % k if x[i] == '1' else 0
            cols.append(col)
        else:
            G = int(c[3:]); L = n + 2 * G + 3
            wire = list(x) + ['0'] * (L - n); layers = []
            for j in range(G):               # layer j starts at step j and reads what layer j-1 wrote from step j on
                q = start; states = []; out = [None] * L
                for i in range(L):
                    states.append(q)
                    if i >= j:
                        q, o = TABLE[q, wire[i]]
                        if i > j: out[i] = o
                layers.append(states); wire = out
            cols.append([str(min(i, G)) + ''.join(layers[j][i] for j in range(G)) for i in range(n + 1)])
    return ['/'.join(col[i] for col in cols) for i in range(n + 1)]

# ---------- graph helpers ----------
def explore(init, symbols, trans):
    """All states reachable from init; edges (u, v, gain, flagged)."""
    index = {init: 0}; order = [init]; edges = []
    i = 0
    while i < len(order):
        u = order[i]; i += 1
        for c in symbols:
            r = trans(u, c)
            if r is None: continue
            v, gain, flag = r
            if v not in index: index[v] = len(order); order.append(v)
            edges.append((index[u], index[v], gain, flag))
    return order, edges

def live_set(n, edges, accepting):
    back = collections.defaultdict(list)
    for (u, v, g, f) in edges: back[v].append(u)
    live = set(accepting); todo = list(live)
    while todo:
        v = todo.pop()
        for u in back[v]:
            if u not in live: live.add(u); todo.append(u)
    return live

def extreme(n, edges, live, sign):
    """sign=+1: largest path gain from state 0 to each live state; sign=-1: smallest.  Fails on an improving cycle."""
    best = {0: 0}
    use = [(u, v, g) for (u, v, g, f) in edges if u in live and v in live]
    for rounds in range(n + 2):
        changed = False
        for (u, v, g) in use:
            if u in best:
                t = best[u] + g
                if v not in best or (t - best[v]) * sign > 0: best[v] = t; changed = True
        if not changed: return best
    raise Fail('a cycle of legal cells changes the count in the wrong direction without bound')

def check(cert, brute_width=20, out=print):
    start = cert['start']; M = cert['language_window']; m = cert['window']; S = cert['scale']
    assert (cert['machine'], start) in ((13815, 'A'), (40374, 'C'))
    col = cert['coloured_windows']
    legal_c = make_legal(col, M)
    legal = make_legal({k: [w for w in v if 'o' not in w] for k, v in col.items()}, M)
    HL = max(M, m) - 1
    Wtab = {}
    for nm, win, val in cert['weights']:
        if (nm, win) in Wtab or not isinstance(val, int): raise Fail('bad weight entry')
        Wtab[nm, win] = val
    rinit, rstep, rname, comps = make_reader(cert['reader'], start)
    def W(d, h):
        k = (rname(d), h[-m:])
        if k not in Wtab: raise Fail(f'no weight for {k}')
        return Wtab[k]
    def has(d, h): return (rname(d), h[-m:]) in Wtab

    # A1: every tape over o, 1 is in the coloured window language
    import itertools
    for L in range(1, M + 1):
        for u in itertools.product('o1', repeat=L):
            u = ''.join(u)
            cands = [u]
            if L >= 2: cands.append('^' + u[:-1])
            if L >= 2 and u[-2] == '1': cands.append(u[:-1] + '$')
            if L >= 3 and u[-3] == '1': cands.append('^' + u[:-2] + '$')
            for w in cands:
                if w not in set(col[str(L)]): raise Fail(f'A1: the seed window {w} is missing')
    if '^$' not in col['2']: raise Fail('A1: the empty tape is missing')
    out('A1 ok: every tape over o, 1 has all its windows in the list')

    # A2: closure of the coloured window language under the coloured tick
    def ctrans(st, c):
        q, nread, hin, pend, hout = st
        if not legal_c(hin + c): return None
        flag = False; hout2 = hout
        if pend is not None:
            if not legal_c(hout + pend): flag = True
            hout2 = (hout + pend)[-(M - 1):]
        q2, s = coloured_cell(q, c)
        return (q2, 1, (hin + c)[-(M - 1):], s if nread else None, hout2), 0, flag
    def cend(st):
        q, nread, hin, pend, hout = st
        if nread and hin[-1] != '1': return None
        if not legal_c(hin + '$'): return None
        tail = [] if pend is None else [pend]; qq = q; first = (nread == 0)
        while qq != 'C':
            qq, s = coloured_cell(qq, 'o')
            if first: first = False
            else: tail.append(s)
        while tail and tail[-1] != '1': tail.pop()
        for s in tail:
            if not legal_c(hout + s): return False
            hout = (hout + s)[-(M - 1):]
        if hout[-1] in 'o0': return False
        return legal_c(hout + '$')
    cinit = (start, 0, '^' * (M - 1), None, '^' * (M - 1))
    order, edges = explore(cinit, 'o01', ctrans)
    acc = []
    for i, st in enumerate(order):
        r = cend(st)
        if r is False: raise Fail(f'A2: the image of a legal coloured tape leaves the list (state {st})')
        if r: acc.append(i)
    live = live_set(len(order), edges, acc)
    for (u, v, g, f) in edges:
        if f and v in live: raise Fail(f'A2: the image of a legal coloured tape leaves the list (state {order[u]})')
    out(f'A2 ok: the coloured window language is closed under a tick ({len(order)} product states, {len(live)} live)')

    # C0, C1: the plain product on K
    def trans(st, c):
        q, nread, hin, din, pend, hout, dout = st
        if not legal(hin + c): return None
        # a missing weight or an output window outside K only matters if the cells read so far can still be completed
        # to a tape of K; such edges are flagged and rejected later if their target is live
        gain = 0; flag = False; hout2, dout2 = hout, dout
        if has(din, hin + c): gain -= W(din, hin + c)
        else: flag = True
        if pend is not None:
            if not legal(hout + pend) or not has(dout, hout + pend): flag = True
            else: gain += W(dout, hout + pend)
            hout2 = (hout + pend)[-HL:]; dout2 = rstep(dout, pend)
        q2, o = TABLE[q, c]
        return (q2, 1, (hin + c)[-HL:], rstep(din, c), o if nread else None, hout2, dout2), gain, flag
    def end(st):
        q, nread, hin, din, pend, hout, dout = st
        if nread and hin[-1] != '1': return None
        if not legal(hin + '$'): return None
        gain = -W(din, hin + '$')
        tail = [] if pend is None else [pend]; qq = q; first = (nread == 0)
        while qq != 'C':
            qq, o = TABLE[qq, '0']
            if first: first = False
            else: tail.append(o)
        while tail and tail[-1] == '0': tail.pop()
        for o in tail:
            if not legal(hout + o): raise Fail(f'C0: the image of a tape of K leaves K (state {st})')
            gain += W(dout, hout + o); hout = (hout + o)[-HL:]; dout = rstep(dout, o)
        if hout[-1] == '0': raise Fail('C0: a committed output cell turned out to be a trailing zero')
        if not legal(hout + '$'): raise Fail(f'C0: the image of a tape of K leaves K (state {st})')
        return gain + W(dout, hout + '$')
    init = (start, 0, '^' * HL, rinit(), None, '^' * HL, rinit())
    try:
        order, edges = explore(init, '01', trans)
    except Fail: raise
    ends = {}
    for i, st in enumerate(order):
        r = end(st)
        if r is not None: ends[i] = r
    live = live_set(len(order), edges, ends)
    for (u, v, g, f) in edges:
        if f and v in live: raise Fail(f'C0: the image of a tape of K leaves K, or a weight is missing (state {order[u]})')
    out(f'C0 ok: K is closed under a tick ({len(order)} product states, {len(live)} live, {len(ends)} accepting)')
    best = extreme(len(order), edges, live, +1)
    worst = max(best[i] + e for i, e in ends.items() if i in best)
    if worst > 0: raise Fail(f'C1: some tape of K has E(F x) - E(x) = {worst} > 0')
    out(f'C1 ok: E(F x) <= E(x) on K; the largest value of E(F x) - E(x) is {worst}')

    # C2: E(x) >= S * width(x) on K
    def ltrans(st, c):
        nread, hin, din = st
        if not legal(hin + c): return None
        if not has(din, hin + c): return (1, (hin + c)[-HL:], rstep(din, c)), 0, True
        return (1, (hin + c)[-HL:], rstep(din, c)), W(din, hin + c) - S, False
    linit = (0, '^' * HL, rinit())
    lorder, ledges = explore(linit, '01', ltrans)
    lends = {}
    for i, (nread, hin, din) in enumerate(lorder):
        if (not nread or hin[-1] == '1') and legal(hin + '$'): lends[i] = W(din, hin + '$')
    llive = live_set(len(lorder), ledges, lends)
    for (u, v, g, f) in ledges:
        if f and v in llive: raise Fail('C2: a weight is missing')
    low = extreme(len(lorder), ledges, llive, -1)
    least = min(low[i] + e for i, e in lends.items() if i in low)
    if least < 0: raise Fail(f'C2: some tape of K has E(x) - S * width(x) = {least} < 0')
    out(f'C2 ok: E(x) >= {S} * width(x) on K; the least value of E(x) - {S} * width(x) is {least} ({len(lorder)} reader states)')

    # brute force on short tapes, computed from the definitions
    def E_direct(x):
        nm = names_direct(x, start, comps); h = '^' * (m - 1); tot = 0
        for i, c in enumerate(x):
            tot += Wtab[nm[i], (h + c)[-m:]]; h = (h + c)[-(m - 1):] if m > 1 else ''
        return tot + Wtab[nm[len(x)], (h + '$')[-m:]]
    def in_K(x):
        h = '^' * HL
        for c in x:
            if not legal(h + c): return False
            h = (h + c)[-HL:]
        return legal(h + '$')
    count = 0; top = None; margin = None
    stack = [('', init, 0)]
    while stack:
        x, st, acc_gain = stack.pop()
        if x == '' or x[-1] == '1':
            e = end(st)
            if e is not None:
                count += 1
                y = tick(start, x)
                if not in_K(y): raise Fail(f'brute force: {x} is in K but its image {y} is not')
                ex, ey = E_direct(x), E_direct(y)
                if ey > ex: raise Fail(f'brute force: E rises on {x}')
                if ex < S * len(x): raise Fail(f'brute force: E is below the width on {x}')
                if acc_gain + e != ey - ex: raise Fail(f'brute force: the graph weight of {x} is not E(F x) - E(x)')
                top = ey - ex if top is None else max(top, ey - ex)
                margin = ex - S * len(x) if margin is None else min(margin, ex - S * len(x))
        if len(x) < brute_width:
            for c in '01':
                r = trans(st, c)
                if r is not None: stack.append((x + c, r[0], acc_gain + r[1]))
    out(f'brute force ok: {count} tapes of K up to width {brute_width}; largest E(F x) - E(x) = {top}, least E(x) - {S} * width = {margin}; '
        'graph weights equal the direct values')

    # the machine: TABLE and the start state against the machine code (rows[2q + bit] = (next state, written bit), state 0 starts)
    code = cert['machine']; rows = []
    for _ in range(6): rows.append(((code % 6) // 2, (code % 6) & 1)); code //= 6
    for v in range(1 << 13):
        q = 0; y = 0
        for i in range(v.bit_length() + 2):
            q, o = rows[2 * q + ((v >> i) & 1)]
            if i and o: y |= 1 << (i - 1)
        x = bin(v)[2:][::-1] if v else ''
        if tick(start, x) != (bin(y)[2:][::-1] if y else ''): raise Fail(f'the table is not machine {cert["machine"]} on input {v}')
    out(f"machine ok: the scanner started in {start} is machine {cert['machine']} on every input below 2^13")

    # the two paper steps, tested on every seed up to width 12, and the conclusion itself
    SW = 12; longest = 0
    for v in range(1 << SW):
        x = bin(v)[2:][::-1] if v else ''; n = len(x)
        c = x.replace('0', 'o'); p = x
        for t in range(n):
            if t >= n - 1 and 'o' in c: raise Fail(f'a seed zero survives {t} ticks on seed {v}')
            c = coloured_tick(start, c); p = tick(start, p)
            if c.replace('o', '0') != p: raise Fail('the colours changed the tape')
        if 'o' in c or not in_K(p): raise Fail(f'seed {v}: the tape after width-many ticks is not in K')
        bound = E_direct(p); seen = set()
        while p not in seen:
            seen.add(p)
            if S * len(p) > bound: raise Fail(f'seed {v}: a later tape is wider than the bound')
            p = tick(start, p)
        longest = max(longest, len(seen))
    out(f'seeds ok: for every seed below 2^{SW}, no seed zero is left after width-many ticks, the tape is then in K, and every later '
        f'tape has width at most E/{S} of that tape until the orbit repeats (at most {longest} more ticks)')
    return True

if __name__ == '__main__':
    cert = json.load(open(sys.argv[1])); bw = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    print(f"certificate {sys.argv[1]}: machine {cert['machine']} (start {cert['start']}), language window {cert['language_window']}, "
          f"weight window {cert['window']}, reader {cert['reader']}, {len(cert['weights'])} weights, scale {cert['scale']}")
    try:
        check(cert, bw)
        print('CERTIFICATE ACCEPTED')
    except Fail as e:
        print('REJECTED:', e); sys.exit(1)
