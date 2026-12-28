"""Codex's question (board, 28 Dec 00:53 UTC): can two fixed words u, v starting with different letters support the whole
binary tree {u,v}* in the lift language, with no prefix?  For each depth k the depth-k filter is a DFA (filter_k.txt, exported as
in the README); {u,v}* passes depth k iff no block sequence from the start state reaches the dead state (closure over states).
Filters are nested, so survivors at depth k are the only candidates at depth k+1.
Usage: python3 two_blocks.py LMAX k0 k1 [dir]"""
import sys, itertools
LMAX, k0, k1 = map(int, sys.argv[1:4]); d = sys.argv[4] if len(sys.argv) > 4 else '.'
def load(k):
    L = open(f'{d}/filter_{k}.txt').read().split('\n'); n, dead = map(int, L[0].split())
    return [list(map(int, L[1+i].split()[:4])) for i in range(n)], dead
words = [''.join(w) for n in range(1, LMAX+1) for w in itertools.product('0123', repeat=n)]
pairs = [(u, v) for u in words for v in words if u[0] < v[0]]
for k in range(k0, k1+1):
    T, dead = load(k)
    def run(q, w):
        for c in w:
            q = T[q][int(c)]
            if q == dead: return dead
        return q
    memo = {}
    def ok(u, v):
        seen = {0}; todo = [0]
        while todo:
            q = todo.pop()
            for w in (u, v):
                key = (q, w); r = memo.get(key)
                if r is None: r = memo[key] = run(q, w)
                if r == dead: return False
                if r not in seen: seen.add(r); todo.append(r)
        return True
    pairs = [p for p in pairs if ok(*p)]
    print(f"depth {k}: pairs (lengths <= {LMAX}, different first letters) whose whole tree passes: {len(pairs)}", pairs[:8], flush=True)
    if not pairs: break
