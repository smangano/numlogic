"""backward.py - the backward tree of a rational loop in the low pair graph, at any width (exact integers).

For a parity word and a width k where it gives a loop (loops.py), list the vertices that reach the loop in at most
c pairs, by depth.  A loop with no predecessor outside itself is isolated: zero cannot reach it.

  python3 -B backward.py WORD DEPTH K1 K2 ...     sizes of the backward tree by depth at each width
  python3 -B backward.py scan DEPTH KMAX WORD ... for each word, every width up to KMAX where it is a loop: does the tree die within DEPTH
"""
import sys
from loops import T, step, loop

def preds(N, Q):
    """All (L, a) with a legal edge L -> N."""
    out = set()
    Ms = []
    if 2 * N < Q: Ms.append(2 * N)
    for t in (2 * N - 1, 2 * N + 2 * Q - 1):
        if t % 3 == 0 and 0 <= t // 3 < Q: Ms.append(t // 3)
    for M in Ms:
        M0 = M % (Q // 2)
        for t in (M0, M0 + Q // 2, M0 + Q):
            for L in (2 * t,) + (((2 * t - 1) // 3,) if (2 * t - 1) % 3 == 0 else ()):
                if 0 <= L < Q and T(L) == t:
                    for a in (0, 1):
                        s = step(L, a, Q)
                        if s and s[0] == N and (T(L) + a * (Q // 2)) % Q == M: out.add(L)
    return out

def tree(word, k, depth):
    r = loop(tuple(map(int, word)), k)
    if r is None: return None
    Q = 1 << k; seen = set(r[1]); front = set(r[1]); sizes = []
    for _ in range(depth):
        new = set()
        for N in front: new |= preds(N, Q)
        front = new - seen; seen |= front; sizes.append(len(front))
        if not front: break
    return sizes, seen, r[1]

if __name__ == "__main__":
    if sys.argv[1] == "scan":
        D, K = int(sys.argv[2]), int(sys.argv[3])
        for word in sys.argv[4:]:
            n = 0; dead = []; mn = None
            for k in range(8, K + 1):
                t = tree(word, k, D)
                if t is None: continue
                n += 1; s = t[0]
                if len(s) < D or s[-1] == 0: dead.append(k)
                elif mn is None or s[-1] < mn[0]: mn = (s[-1], k)
            print(word, "depth", D, "widths up to", K, ":", n, "| tree dies at:", dead, "| smallest last layer (size, k):", mn, flush=True)
        sys.exit()
    word, depth = sys.argv[1], int(sys.argv[2])
    for k in map(int, sys.argv[3:]):
        t = tree(word, k, depth)
        print("k=%d" % k, "not a loop" if t is None else "new vertices by depth: %s" % t[0], flush=True)
