"""Priced automata that read from the top bit down (reverse-deterministic).

Same certificate as wdfa.py except that the automaton starts in state 0 at
the top one of the canonical word and reads towards the low end; the end
charge is for the state after the lowest bit.  The scanners still read low
bit first, so the product guesses the automaton state below each bit; a
word has exactly one consistent guess, so the longest-path bound is exact.

Usage:  wdfa_rev.py CODE N G [PREFIX_LEN WORKERS]
"""
import sys
import wdfa
from mach import comp_init, comp_step


def counts(f, n, x):
    v = [0] * (3 * n)
    s = 0
    for i in range(x.bit_length() - 1, -1, -1):
        b = (x >> i) & 1
        v[2 * s + b] += 1
        s = f[2 * s + b]
    v[2 * n + s] += 1
    return v


def product(rows, f, n, g):
    Z = 3 * g
    pre = {}
    for s in range(n):
        for b in (0, 1):
            pre.setdefault((f[2 * s + b], b), []).append(s)
    index = {}
    edges = []
    todo = []
    def node(k):
        i = index.get(k)
        if i is None:
            i = index[k] = len(index)
            todo.append(k)
        return i
    src = node("src")
    cs0 = comp_init(g)
    sstart = [(0, 1, {2 * n: -1})] + [(c, 0, {2 * n + c: -1}) for c in range(n)]
    tstart = [(0, 1, {2 * n: 1})] + [(c, 0, {2 * n + c: 1}) for c in range(n)]
    for (c1, sm, w1) in sstart:
        for (c2, tm, w2) in tstart:
            co = dict(w1)
            for k, v in w2.items():
                co[k] = co.get(k, 0) + v
            edges.append((src, node((cs0, c1, sm, c2, tm, 0)), co))
    accept = []
    while todo:
        k = todo.pop()
        if k == "src":
            continue
        u = index[k]
        cs, c1, sm, c2, tm, z = k
        if sm and tm and z == Z:
            accept.append(u)
        for b in (0, 1):
            if sm and b:
                continue
            cs2, o = comp_step(rows, cs, b)
            if o is not None and tm and o:
                continue
            if sm:
                sopts = [(0, 1, min(z + 1, Z), {})]
            else:
                sopts = []
                for s in pre.get((c1, b), ()):
                    sopts.append((s, 0, 0, {2 * s + b: -1}))
                    if b and s == 0:
                        sopts.append((0, 1, 0, {2 * s + b: -1}))
            if o is None or tm:
                topts = [(c2, tm, {})]
            else:
                topts = []
                for t in pre.get((c2, o), ()):
                    topts.append((t, 0, {2 * t + o: 1}))
                    if o and t == 0:
                        topts.append((0, 1, {2 * t + o: 1}))
            for (s2, sm2, z2, w1) in sopts:
                for (t2, tm2, w2) in topts:
                    co = dict(w1)
                    for kk, vv in w2.items():
                        co[kk] = co.get(kk, 0) + vv
                    edges.append((u, node((cs2, s2, sm2, t2, tm2, z2)), co))
    back = {}
    for (u, v, co) in edges:
        back.setdefault(v, []).append(u)
    live = set(accept)
    stack = list(accept)
    while stack:
        v = stack.pop()
        for u in back.get(v, ()):
            if u not in live:
                live.add(u); stack.append(u)
    edges = [e for e in edges if e[0] in live and e[1] in live]
    return len(index), edges, accept


wdfa.counts = counts
wdfa.product = product

if __name__ == "__main__":
    wdfa.main()
