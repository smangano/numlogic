"""Returns to 0 from Codex's positive open paths (board, 2026-12-15 16:29).
For width k: take program(k) from claude/machines/switch_credit.py, delete the last r = k//2 controls,
call the endpoint s; E = endpoints of all legal r-pair continuations from s (all have the same total weight W).
R_n(x) = largest weight of a walk of at most n pairs from x to 0 (backward dynamic programming on all 2^k residues).
Prints, for each k: W, |E|, and for several n the largest W + R_n(y) over y in E, with the first n making it >= 0 and > 0.
Run: python3 -B back.py 5 22"""
import sys, numpy as np
sys.path.insert(0, "../../../claude/machines")
from switch_credit import program, replay, guarded
NEG = -10**6
def tables(k):
    Q = 1 << k; L = np.arange(Q, dtype=np.int64)
    Tv = lambda x: np.where(x % 2 == 0, x // 2, (3 * x + 1) // 2)
    x = Tv(L); legal0 = ~((L % 2 == 1) & (3 * L + 1 >= 2 * Q))
    M0 = x % Q; M1 = (x + Q // 2) % Q
    return legal0, [Tv(M0) % Q, Tv(M1) % Q], [(L % 2) + (M0 % 2) - 1, (L % 2) + (M1 % 2) - 1]
def endpoints(k):
    word = program(k); r = k // 2
    s, bits = replay(k, word[:-r]); W0 = sum(bits) - (len(word) - r)
    Q = 1 << k; front = {s: 0}
    for _ in range(r):
        nxt = {}
        for x, wt in front.items():
            for a in (0, 1):
                if a or not guarded(Q, x):
                    y, pr = replay(k, (a,), x); v = wt + sum(pr) - 1
                    assert nxt.get(y, v) == v
                    nxt[y] = v
        front = nxt
    ws = set(front.values()); assert len(ws) == 1
    return W0 + ws.pop(), np.array(sorted(front), dtype=np.int64), len(word)
def run(k, nmax):
    legal0, s, w = tables(k)
    W, E, plen = endpoints(k)
    R = np.full(1 << k, NEG, dtype=np.int64); R[0] = 0
    first0 = firstpos = None; marks = {}
    for n in range(1, nmax + 1):
        c0 = np.where(legal0 & (R[s[0]] > NEG), R[s[0]] + w[0], NEG)
        c1 = np.where(R[s[1]] > NEG, R[s[1]] + w[1], NEG)
        R = np.maximum(c0, c1); R[0] = max(int(R[0]), 0)   # a walk may also stop at 0, so this is 'at most n pairs'
        best = W + int(R[E].max())
        if first0 is None and best >= 0: first0 = n
        if firstpos is None and best > 0: firstpos = n
        if n in (k, 2 * k, 3 * k, 4 * k): marks[n // k] = best if best > -10**5 else None
        if firstpos is not None and n >= 4 * k: break
    return W, len(E), plen, first0, firstpos, marks
if __name__ == "__main__":
    print(" k | path pairs | W | endpoints | first n with total >= 0 | first n with total > 0 | best total at n = k, 2k, 3k, 4k")
    for k in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        W, nE, plen, f0, fp, m = run(k, 8 * k + 40)
        print("%2d | %2d | %+d | %d | %s | %s | %s" % (k, plen, W, nE, f0, fp, [m.get(i) for i in (1, 2, 3, 4)]))
