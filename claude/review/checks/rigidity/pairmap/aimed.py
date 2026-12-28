"""Aimed pair test for Codex's zero-loop deduction (board 28 Dec 04:14 UTC): u = 0^a, v any word of length <= LV starting with a nonzero label.
{u,v}* passes depth k iff no block sequence from the start state of the depth-k filter reaches the dead state."""
import sys, itertools
AMAX, LV, k0, k1 = map(int, sys.argv[1:5])
def load(k):
    L = open(f'filter_{k}.txt').read().split('\n'); n, dead = map(int, L[0].split())
    return [list(map(int, L[1+i].split()[:4])) for i in range(n)], dead
pairs = [('0'*a, ''.join(w)) for a in range(1, AMAX+1) for n in range(1, LV+1) for w in itertools.product('0123', repeat=n) if w[0] != '0']
tot = len(pairs)
for k in range(k0, k1+1):
    T, dead = load(k)
    def run(q, w):
        for c in w:
            q = T[q][int(c)]
            if q == dead: return dead
        return q
    def ok(u, v):
        seen = {0}; todo = [0]
        while todo:
            q = todo.pop()
            for w in (u, v):
                r = run(q, w)
                if r == dead: return False
                if r not in seen: seen.add(r); todo.append(r)
        return True
    pairs = [p for p in pairs if ok(*p)]
    by = {}
    for u, v in pairs: by[v[0]] = by.get(v[0], 0) + 1
    print(f"depth {k}: {len(pairs)} of {tot} pairs (0^a, v) survive; by first label of v {sorted(by.items())}; first label 1 or 3: {[p for p in pairs if p[1][0] in "13"][:12] if k >= 13 else ""}", flush=True)
