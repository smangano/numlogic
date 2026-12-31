"""Exact payback test for n-state scanners: width(x) + f(state of a stack of d scans at the top one of x) never increases."""
import sys
from collections import deque
G = 6
MIND = 1
def dec(code, n):
    T = {}
    for q in range(n):
        for b in range(2):
            v = code % (2*n); code //= 2*n; T[q, b] = (v//2, v & 1)
    return T
def solve(T, n, depth):
    def adv(stack, bit):
        after = []; b = bit
        for s in (stack + (0,))[:depth]:
            s, b = T[s, b]; after.append(s)
        return tuple(after)
    start = (0, (), (), None, 0, False)
    seen = {start}; todo = deque([start]); edges = {}
    while todo:
        q, u, v, vl, gap, st = todo.popleft()
        for bit in (0, 1):
            q2, o = T[q, bit]; u2 = adv(u, bit)
            if st:
                v2 = adv(v, o); vl2, gap2 = (v2, 0) if o else (vl, min(gap+1, G))
            else: v2, vl2, gap2 = v, vl, gap
            nd = (q2, u2, v2, vl2, gap2, True)
            if nd not in seen: seen.add(nd); todo.append(nd)
            if bit == 1:
                r = q2; d = v2; last = None; size = 0
                for i in range(n-1):
                    r2, a = T[r, 0]; r = r2; d = adv(d, a)
                    if a: last = d; size = i+1
                if size: dest = last; w = size - 1
                elif vl2 is not None: dest = vl2; w = -1 - gap2
                else: continue
                if edges.get((u2, dest), -99) < w: edges[u2, dest] = w
    rank = {s: 0 for e in edges for s in e}
    for _ in range(len(rank)+1):
        ch = False
        for (a, b), w in edges.items():
            if rank[a] < w + rank[b]: rank[a] = w + rank[b]; ch = True
        if not ch: return max(rank.values()) - min(rank.values())
    return None
def level(code, n, maxd):
    T = dec(code, n)
    for d in range(MIND, maxd+1):
        r = solve(T, n, d)
        if r is not None: return d, r
    return 0, 0
def work(args):
    code, n, maxd = args
    return code, level(code, n, maxd)
if __name__ == "__main__":
    from multiprocessing import Pool
    n = int(sys.argv[1]); maxd = int(sys.argv[3])
    import os
    globals()['MIND'] = int(os.environ.get('MIND', 1))
    codes = [int(l.split()[0]) for l in open(sys.argv[2])]
    if len(sys.argv) > 5: codes = codes[int(sys.argv[4]):int(sys.argv[5])]
    with Pool(4) as p:
        for code, (d, r) in p.imap(work, [(c, n, maxd) for c in codes], chunksize=200):
            print(code, d, r)
