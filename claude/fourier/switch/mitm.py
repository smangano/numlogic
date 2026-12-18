"""Meet-in-the-middle search for a control word from src to dst in the pair graph at large width k.
Forward layers from src and backward layers from dst are grown without global deduplication and
intersected.  Every word found is replayed with graph.walk before it is printed.
Run: python3 mitm.py 35     (about a minute; 45 needs several GB of memory)"""
import sys, numpy as np
from graph import walk, Ak

def Tv(x): return np.where(x % 2 == 0, x // 2, (3 * x + 1) // 2)

def fwd_layer(L, k):
    Q = 1 << k; out = []
    for a in (0, 1):
        idx = np.arange(len(L)) if a == 1 else np.nonzero(~((L % 2 == 1) & (3 * L + 1 >= 2 * Q)))[0]
        M = (Tv(L[idx]) + a * (Q // 2)) % Q
        out.append((Tv(M) % Q, idx, np.full(len(idx), a, dtype=np.int8)))
    N = np.concatenate([o[0] for o in out]); P = np.concatenate([o[1] for o in out]); C = np.concatenate([o[2] for o in out])
    N, i = np.unique(N, return_index=True)
    return N, P[i], C[i]

def bwd_layer(N, k):
    """All (L, a) with an edge L -a-> N', N' in N.  Returns L, index into N, control."""
    Q = 1 << k; H = Q // 2
    idxN = np.arange(len(N))
    # M with T(M) = N mod Q, 0 <= M < Q
    Ms = [(2 * N[N < H], idxN[N < H])]
    for c in (0, 1):
        num = 2 * N + 2 * c * Q - 1
        ok = (num % 3 == 0) & (num // 3 < Q)
        Ms.append((num[ok] // 3, idxN[ok]))
    M = np.concatenate([m[0] for m in Ms]); iM = np.concatenate([m[1] for m in Ms])
    # x = T(L) as an integer in [0, 1.5Q), with control a
    xs = [(M, iM, 0), (M + H, iM, 1), (M[M >= H] - H, iM[M >= H], 1)]
    Ls = []
    for x, ix, a in xs:
        e = 2 * x < Q
        Ls.append((2 * x[e], ix[e], a))
        num = 2 * x - 1; o = (num % 3 == 0) & (num // 3 < Q) & (num > 0)
        Ls.append((num[o] // 3, ix[o], a))
    L = np.concatenate([l[0] for l in Ls]); I = np.concatenate([l[1] for l in Ls])
    C = np.concatenate([np.full(len(l[0]), l[2], dtype=np.int8) for l in Ls])
    L, i = np.unique(L, return_index=True)
    return L, I[i], C[i]

def search(src, dst, k, fdepth, bmax):
    F = [(np.array([src], dtype=np.int64), None, None)]
    for _ in range(fdepth): F.append(fwd_layer(F[-1][0], k))
    B = [(np.array([dst], dtype=np.int64), None, None)]
    last = F[-1][0]
    while True:
        hit = np.intersect1d(last, B[-1][0])
        if len(hit): break
        if len(B[-1][0]) > bmax: return None
        B.append(bwd_layer(B[-1][0], k))
    x = int(hit[0]); w = ""
    y = x
    for d in range(len(F) - 1, 0, -1):
        N, P, C = F[d]; i = int(np.searchsorted(N, y)); w = str(int(C[i])) + w; y = int(F[d - 1][0][P[i]])
    y = x
    for d in range(len(B) - 1, 0, -1):
        L, I, C = B[d]; i = int(np.searchsorted(L, y)); w += str(int(C[i])); y = int(B[d - 1][0][I[i]])
    return w

if __name__ == "__main__":
    # the backward step is checked against the forward step on a small width
    k = 11; Q = 1 << k
    from graph import step
    for N in range(Q):
        want = sorted({L for L in range(Q) for a in (0, 1) if step(L, a, k) and step(L, a, k)[1] == N})
        got = bwd_layer(np.array([N], dtype=np.int64), k)[0].tolist()
        assert want == got, (N, want, got)
    print("backward step agrees with forward step for all residues at k = 11")
    for k in map(int, sys.argv[1:]):
        A = Ak(k)
        fd = min(k // 2 + 4, 23)
        for name, s, d in (("A->0", A, 0), ("0->A", 0, A)):
            w = search(s, d, k, fd, 1 << (k - fd + 6))
            if w is None: print("k=%d %s: not found within the search limits" % (k, name)); continue
            end, wt, _ = walk(s, w, k); assert end == d
            print("k=%d A=%d %s: %s  (%d pairs, weight %+d)" % (k, A, name, w, len(w), wt))
