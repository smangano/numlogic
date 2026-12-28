"""Codes that lift k times = domain of the k-fold composition of Codex's lift transducer (regular for each k by Elgot and Mezei).
Minimal DFA size of each, and whether the sets stop shrinking."""
import itertools
TR = {(0, 0): [(0, 0), (1, 1)], (0, 1): [(3, 0)], (1, 1): [(2, 1)], (2, 0): [(0, 1)], (2, 1): [(3, 1)], (3, 0): [(1, 0)], (3, 1): [(2, 0)]}
def step(state, x):                   # state = tuple of extra bits, one per lift level; returns the possible next states
    res = set()
    def go(i, letter, acc):
        if i == len(state): res.add(tuple(acc)); return
        for o, a2 in TR.get((letter, state[i]), []): go(i + 1, o, acc + [a2])
    go(0, x, []); return res
def dfa(k):
    start = frozenset(itertools.product((0, 1), repeat=k)); seen = {start: 0}; todo = [start]; delta = {}
    while todo:
        S = todo.pop()
        for x in range(4):
            S2 = frozenset(t for s in S for t in step(s, x)); delta[seen[S], x] = S2
            if S2 not in seen: seen[S2] = len(seen); todo.append(S2)
    n = len(seen); acc = [bool(S) for S in sorted(seen, key=seen.get)]; d = {(i, x): seen[delta[i, x]] for i in range(n) for x in range(4)}
    part = [int(a) for a in acc]                          # Moore minimisation
    while True:
        sig = {}; new = [sig.setdefault((part[i],) + tuple(part[d[i, x]] for x in range(4)), len(sig)) for i in range(n)]
        if len(set(new)) == len(set(part)): return n, len(set(new)), d, acc
        part = new
def words(d, acc, L):
    c = 0
    for w in itertools.product(range(4), repeat=L):
        s = 0
        for x in w: s = d[s, x]
        c += acc[s]
    return c
for k in range(1, 7):
    n, m, d, acc = dfa(k); print(f"lift {k} times: subset states {n}, minimal DFA {m} states, words of length 8 that lift: {words(d, acc, 8)} of 65536", flush=True)
