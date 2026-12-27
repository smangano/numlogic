"""Steering: when can a reader at cut k copy ANY path of Codex's quotient system R?
The low part matters only through its column class kappa: q = kappa[0] is the state entering the high part H, H' = g_q(H) (C acts as A on even H,
as B on odd H), the emitted bit at the cut is e = h xor [q != A] (h = H mod 2), and the next class is f(kappa, e).
A block is steerable if for every wanted control c in {A, B} and every parity h some class in it gives c and leads to a steerable block (greatest fixed point).
If the start block is steerable, the reader follows every path of R, so it is escaped whenever R is unbounded (and, by Codex's transfer, only then)."""
import os, sys, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'pairs'))
from cols import column
T = [1494 // 6 ** j % 6 for j in range(6)]
def scan_low(L, k):                      # emitted bits of the low k bits from A, and the state after them
    o = q = 0
    for i in range(k): e = T[2 * q + (L >> i & 1)]; o |= (e & 1) << i; q = e >> 1
    return o, q
def system(k):
    cl = {}; rep = {}
    for L in range(1 << k):
        w = column(L, k); cl[L] = w; rep.setdefault(w, L)
    names = sorted(rep); idx = {w: i for i, w in enumerate(names)}
    nxt = {}; bad = 0
    for L in range(1 << k):
        o, q = scan_low(L, k); assert 'ABC'[q] == cl[L][0]
        for e in (0, 1):
            L2 = (o >> 1) | (e << (k - 1)); t = idx[cl[L2]]
            key = (idx[cl[L]], e); bad += nxt.setdefault(key, t) != t
    return names, nxt, bad
def effect(q, h): return 0 if q == 'A' else 1 if q == 'B' else h
def steerable(blocks, names, nxt):
    bid = {}
    for i, B in enumerate(blocks):
        for x in B: bid[x] = i
    G = set(range(len(blocks)))
    while True:
        G2 = {i for i in G if all(any(effect(names[x][0], h) == c and bid[nxt[x, h ^ (names[x][0] != 'A')]] in G for x in blocks[i]) for c in (0, 1) for h in (0, 1))}
        if G2 == G: return G
        G = G2
if __name__ == '__main__':
    for k in range(2, 9):
        names, nxt, bad = system(k); n = len(names)
        print(f"cut {k}: {n} classes, next class depends on the class alone: {bad == 0}, one block steerable: {bool(steerable([list(range(n))], names, nxt))}", end='')
        if k <= 7:
            tot = ok = some = 0
            for m in range(1, 2 ** (n - 1)):
                b0 = [x for x in range(n) if m >> x & 1]; b1 = [x for x in range(n) if not m >> x & 1]
                G = steerable([b0, b1], names, nxt); tot += 1; ok += len(G) == 2; some += len(G) > 0
            print(f" | two-block readers: {tot}, both blocks steerable {ok}, at least one {some}", end='')
        print(flush=True)

def follows_all(blocks, names, nxt):
    """Lookahead version: the reader knows the whole path of R in advance. As a nondeterministic automaton on letters (c, h) whose states are blocks,
    it must have a run on every finite word; subset construction from the set of all blocks (any start below 2^k), fail if the empty set is reachable."""
    bid = {x: i for i, B in enumerate(blocks) for x in B}
    step = {}
    for i, B in enumerate(blocks):
        for c in (0, 1):
            for h in (0, 1):
                step[i, c, h] = frozenset(bid[nxt[x, h ^ (names[x][0] != 'A')]] for x in B if effect(names[x][0], h) == c)
    start = frozenset(range(len(blocks))); seen = {start}; todo = [start]
    while todo:
        S = todo.pop()
        for c in (0, 1):
            for h in (0, 1):
                S2 = frozenset().union(*[step[i, c, h] for i in S])
                if not S2: return False
                if S2 not in seen: seen.add(S2); todo.append(S2)
    return True
