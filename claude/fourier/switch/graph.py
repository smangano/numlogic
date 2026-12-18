"""Low-residue pair graph of the carry switch (notes/switch-zero.md).
Node L mod Q = 2^k, control a in {0,1}:  M = (T(L) + a*Q/2) mod Q,  N = T(M) mod Q,
with a = 1 forced when L is odd and 3L+1 >= 2Q.  Weight = parity(L) + parity(M) - 1."""
import numpy as np

def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2

def step(L, a, k):
    Q = 1 << k
    if a == 0 and L % 2 == 1 and 3 * L + 1 >= 2 * Q: return None
    M = (T(L) + a * (Q // 2)) % Q
    return M, T(M) % Q, (L % 2) + (M % 2) - 1

def walk(L, ctrl, k):
    w = 0; par = ""
    for c in ctrl:
        r = step(L, int(c), k); assert r is not None, "illegal control"
        par += str(L % 2) + str(r[0] % 2); L = r[1]; w += r[2]
    return L, w, par

def Ak(k):
    Q = 1 << k; assert (3 * Q - 19) % 11 == 0; return (3 * Q - 19) // 11

def bfs(src, dst, k):
    """Shortest control word from src to dst (numpy BFS over all 2^k residues)."""
    Q = 1 << k
    par = np.full(Q, -1, dtype=np.int64); how = np.zeros(Q, dtype=np.int8)
    par[src] = src; fr = np.array([src], dtype=np.int64)
    Tv = lambda x: np.where(x % 2 == 0, x // 2, (3 * x + 1) // 2)
    while len(fr) and par[dst] < 0:
        nxt = []
        for a in (0, 1):
            ok = fr if a == 1 else fr[~((fr % 2 == 1) & (3 * fr + 1 >= 2 * Q))]
            M = (Tv(ok) + a * (Q // 2)) % Q; N = Tv(M) % Q
            new = par[N] < 0
            N2, i = np.unique(N[new], return_index=True)
            par[N2] = ok[new][i]; how[N2] = a; nxt.append(N2)
        fr = np.concatenate(nxt) if nxt else np.array([], dtype=np.int64)
    if par[dst] < 0: return None, int((par >= 0).sum())
    w = ""; x = dst
    while x != src: w = str(int(how[x])) + w; x = int(par[x])
    return w, int((par >= 0).sum())

if __name__ == "__main__":
    assert walk(7, "0001", 5)[:2] == (0, 1) and walk(0, "10100010", 5)[:2] == (7, -4)
    assert walk(8935, "0101000110110110", 15)[:2] == (0, 7)
    for k in (5, 15, 25):
        A = Ak(k)
        w, seen = bfs(A, 0, k)
        print("k=%d A=%d  A->0:" % (k, A), w, "weight", walk(A, w, k)[1] if w else None, "| nodes seen", seen, "of", 1 << k)
        w2, seen2 = bfs(0, A, k)
        print("       0->A:", w2, "weight", walk(0, w2, k)[1] if w2 else None, "| nodes seen", seen2)
