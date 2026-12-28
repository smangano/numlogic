"""Move-history strip for 1494 (test proposed in my review of PR 113). State = the last m moves. For each state the set of true conditional
chances of G over all full histories (length m..L-1) ending in that state; a history-uniform rule must allow any of them at each visit.
Worst long-run mean gain = value of the average-reward problem where the chance of G may be chosen anywhere between the least and the
largest such value (relative value iteration). Histories with fewer than MIN inputs behind them are ignored."""
import sys
L = 13; MIN = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
cnt = {}
for line in open(sys.argv[1]):
    l, h, c = map(int, line.split()); cnt[(l, h)] = c
def pG(l, h):
    c = cnt.get((l, h), 0)
    return None if c < MIN else cnt.get((l+1, 2*h+1), 0) / c
tot = cnt[(0, 0)]
print("true mean gain by tick:", " ".join("%.4f" % ((3*sum(c for (l, h), c in cnt.items() if l == t+1 and h & 1) - 2*tot) / tot) for t in range(L)))
for m in range(0, 9):
    lo = {}; hi = {}; num = {}
    for l in range(m, L):
        for h in range(1 << l):
            p = pG(l, h)
            if p is None: continue
            s = h & ((1 << m) - 1)
            lo[s] = min(lo.get(s, 1), p); hi[s] = max(hi.get(s, 0), p); num[s] = num.get(s, 0) + 1
    S = sorted(hi); nxt = lambda s, g: ((2*s + g) & ((1 << m) - 1)) if m else 0
    S = [s for s in S]; ok = set(S)
    V = {s: 0.0 for s in S}; gain = 0
    for it in range(4000):
        W = {}
        for s in S:
            best = -1e9
            for p in (lo[s], hi[s]):
                a, b = nxt(s, 1), nxt(s, 0)
                if (a not in ok and p > 0) or (b not in ok and p < 1): continue
                val = p * (1 + V.get(a, 0)) + (1 - p) * (-2 + V.get(b, 0)); best = max(best, val)
            W[s] = best
        ref = W[S[-1]]; gain = ref - V[S[-1]] if it else 0
        d = max(abs(W[s] - ref - V[s]) for s in S); V = {s: W[s] - ref for s in S}
        if it > 5 and d < 1e-12: gain = ref; break
        gain = ref
    spread = max(hi[s] - lo[s] for s in S)
    print(f"m = {m}: states {len(S)}, largest spread of P(G) inside one state {spread:.4f}, worst long-run mean gain per tick {gain:+.4f}")
