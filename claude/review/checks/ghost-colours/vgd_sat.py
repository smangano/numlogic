#!/usr/bin/env python3
"""Variable-gap descent, sample-based SAT identification.

Scanner: 13815 (start A) or 40374 (start C), in the 13815 labelling.
Base potential (fixed, not searched): P0(x) = width(x) + number of zero cells below the top one.

Unknown: a DFA with n states that reads the tape (low cell first, or top cell first with --top),
with two outputs on the state reached at the end of the tape:
    e in {0..E}   a bounded correction,
    s in {1..k}   how many ticks to hop.
Constraint for every sample tape x:   P0(F^s(x)) + e(F^s(x)) <= P0(x) + e(x)   with s = s(x).

If the constraint holds for every tape, then every orbit stays below width P0(x) + E + k, so it repeats.
This script only fits samples (all tapes of width <= N).  A model is a candidate, not a proof.
"""
import sys, argparse, time, json
from pysat.solvers import Cadical153, Glucose4

T = {('A', 0): ('B', 1), ('A', 1): ('C', 0), ('B', 0): ('C', 1), ('B', 1): ('B', 1), ('C', 0): ('C', 0), ('C', 1): ('A', 1)}


def raw(s, u):
    q = s; i = 0; y = 0
    while (u >> i) or q != 'C':
        b = (u >> i) & 1
        q, o = T[q, b]
        y |= o << i
        i += 1
    return y


def P0(x):
    return 2 * x.bit_length() - bin(x).count('1')


def word(x, top):
    w = [(x >> i) & 1 for i in range(x.bit_length())]
    return tuple(reversed(w)) if top else tuple(w)


class Vars:
    def __init__(self): self.n = 0
    def new(self):
        self.n += 1; return self.n


def build(start, N, n, E, k, top, extra=()):
    V = Vars(); cls = []
    # samples
    samples = list(range(1 << N)) + [x for x in extra if x >= (1 << N)]
    succ = {}
    for x in samples:
        y = x; L = []
        for s in range(1, k + 1):
            y = raw(start, y) >> 1
            L.append(y)
        succ[x] = L
    # trie
    node = {(): 0}; children = []   # (parent, bit, child)
    def add(w):
        for i in range(1, len(w) + 1):
            p = w[:i]
            if p not in node:
                node[p] = len(node); children.append((node[w[:i - 1]], w[i - 1], node[p]))
        return node[w]
    tape_node = {}
    for x in samples:
        tape_node[x] = add(word(x, top))
    for x in samples:
        for y in succ[x]:
            if y not in tape_node: tape_node[y] = add(word(y, top))
    M = len(node)
    # variables
    y_ = [[[V.new() for _ in range(n)] for _ in range(2)] for _ in range(n)]
    xs = [[V.new() for _ in range(n)] for _ in range(M)]
    ge = [[None] + [V.new() for _ in range(E)] for _ in range(n)]          # ge[q][j], j = 1..E
    sel = [[None] + [V.new() for _ in range(k)] for _ in range(n)]         # sel[q][s], s = 1..k
    # DFA: exactly one target
    for q in range(n):
        for b in range(2):
            cls.append(y_[q][b][:])
            for a in range(n):
                for c in range(a + 1, n): cls.append([-y_[q][b][a], -y_[q][b][c]])
    cls.append([xs[0][0]])
    for v in range(M):
        cls.append(xs[v][:])
        for a in range(n):
            for c in range(a + 1, n): cls.append([-xs[v][a], -xs[v][c]])
    for (p, b, c) in children:
        for q in range(n):
            for r in range(n):
                cls.append([-xs[p][q], -y_[q][b][r], xs[c][r]])
                cls.append([-xs[p][q], -xs[c][r], y_[q][b][r]])
    for q in range(n):
        for j in range(1, E): cls.append([-ge[q][j + 1], ge[q][j]])
        cls.append(sel[q][1:])
        for a in range(1, k + 1):
            for c in range(a + 1, k + 1): cls.append([-sel[q][a], -sel[q][c]])
    # node-level copies of the outputs
    g = {}; t = {}
    def gvar(v):
        if v not in g:
            g[v] = [None] + [V.new() for _ in range(E)]
            for q in range(n):
                for j in range(1, E + 1):
                    cls.append([-xs[v][q], -g[v][j], ge[q][j]])
                    cls.append([-xs[v][q], g[v][j], -ge[q][j]])
        return g[v]
    def tvar(v):
        if v not in t:
            t[v] = [None] + [V.new() for _ in range(k)]
            for q in range(n):
                for s in range(1, k + 1):
                    cls.append([-xs[v][q], -t[v][s], sel[q][s]])
                    cls.append([-xs[v][q], t[v][s], -sel[q][s]])
        return t[v]
    for x in samples:
        v = tape_node[x]; gv = gvar(v); tv = tvar(v); p = P0(x)
        for s in range(1, k + 1):
            yv = succ[x][s - 1]; u = tape_node[yv]; d = P0(yv) - p
            if d <= -E: continue                     # always fine
            gu = gvar(u)
            for j in range(0, E + 1):
                if j + d <= 0: continue
                c = [-tv[s]]
                if j > 0: c.append(-gu[j])
                if j + d <= E: c.append(gv[j + d])
                cls.append(c)
    # symmetry breaking: states numbered in BFS order, bit 0 before bit 1
    if n > 1:
        tr = [[None] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                tr[i][j] = V.new()
                cls.append([-tr[i][j], y_[i][0][j], y_[i][1][j]])
                cls.append([tr[i][j], -y_[i][0][j]]); cls.append([tr[i][j], -y_[i][1][j]])
        par = [[None] * n for _ in range(n)]
        for j in range(1, n):
            for i in range(j):
                par[j][i] = V.new()
                cls.append([-par[j][i], tr[i][j]])
                for h in range(i): cls.append([-par[j][i], -tr[h][j]])
                cls.append([par[j][i], -tr[i][j]] + [tr[h][j] for h in range(i)])
            cls.append([par[j][i] for i in range(j)])
        for j in range(1, n - 1):
            for i in range(j):
                for h in range(i): cls.append([-par[j][i], -par[j + 1][h]])
                # same parent: j reached by bit 0, j+1 by bit 1 only
                cls.append([-par[j][i], -par[j + 1][i], y_[i][0][j]])
    return V, cls, dict(y=y_, ge=ge, sel=sel, M=M, samples=len(samples))


def decode(model, info, n, E, k):
    pos = set(l for l in model if l > 0)
    delta = [[next(r for r in range(n) if info['y'][q][b][r] in pos) for b in range(2)] for q in range(n)]
    e = [sum(1 for j in range(1, E + 1) if info['ge'][q][j] in pos) for q in range(n)]
    s = [next(a for a in range(1, k + 1) if info['sel'][q][a] in pos) for q in range(n)]
    return delta, e, s


def run_dfa(delta, x, top):
    q = 0
    for b in word(x, top): q = delta[q][b]
    return q


def test(start, delta, e, s, top, xs):
    """Return the first tape in xs that violates the constraint, or None."""
    for x in xs:
        q = run_dfa(delta, x, top); y = x
        for _ in range(s[q]): y = raw(start, y) >> 1
        if P0(y) + e[run_dfa(delta, y, top)] > P0(x) + e[q]: return x
    return None


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('start'); ap.add_argument('N', type=int); ap.add_argument('n', type=int)
    ap.add_argument('--E', type=int, default=8); ap.add_argument('--k', type=int, default=3)
    ap.add_argument('--top', action='store_true'); ap.add_argument('--out')
    ap.add_argument('--check', type=int, default=0, help='also test the model on all tapes below 2^CHECK')
    a = ap.parse_args()
    t0 = time.time()
    V, cls, info = build(a.start, a.N, a.n, a.E, a.k, a.top)
    t1 = time.time()
    sol = Cadical153(bootstrap_with=cls)
    ok = sol.solve()
    t2 = time.time()
    print(f"start {a.start} N={a.N} n={a.n} E={a.E} k={a.k} {'top' if a.top else 'low'}-first: vars {V.n} clauses {len(cls)} nodes {info['M']} "
          f"build {t1 - t0:.1f}s solve {t2 - t1:.1f}s -> {'SAT' if ok else 'UNSAT'}", flush=True)
    if ok:
        delta, e, s = decode(sol.get_model(), info, a.n, a.E, a.k)
        print("delta", delta); print("e", e); print("hop", s)
        if a.out: json.dump(dict(start=a.start, top=a.top, E=a.E, k=a.k, delta=delta, e=e, hop=s), open(a.out, 'w'))
        if a.check:
            bad = test(a.start, delta, e, s, a.top, range(1 << a.check))
            print("first violation below 2^%d:" % a.check, bad, "" if bad is None else f"(width {bad.bit_length()})")
