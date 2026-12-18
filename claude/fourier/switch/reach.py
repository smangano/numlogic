"""For each width k: how many residues can reach 0, how many 0 can reach, and the size of the
strongly connected component of 0, in the pair graph of graph.py."""
import sys, numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components, breadth_first_order

def edges(k):
    Q = 1 << k; L = np.arange(Q, dtype=np.int64)
    Tv = lambda x: np.where(x % 2 == 0, x // 2, (3 * x + 1) // 2)
    src = []; dst = []
    for a in (0, 1):
        ok = L if a == 1 else L[~((L % 2 == 1) & (3 * L + 1 >= 2 * Q))]
        M = (Tv(ok) + a * (Q // 2)) % Q
        src.append(ok); dst.append(Tv(M) % Q)
    return np.concatenate(src), np.concatenate(dst), Q

for k in range(2, int(sys.argv[1]) + 1):
    s, d, Q = edges(k)
    G = csr_matrix((np.ones(len(s), dtype=np.int8), (s, d)), shape=(Q, Q))
    fwd = len(breadth_first_order(G, 0, directed=True, return_predecessors=False))
    bwd = len(breadth_first_order(G.T.tocsr(), 0, directed=True, return_predecessors=False))
    n, lab = connected_components(G, directed=True, connection="strong")
    scc0 = int((lab == lab[0]).sum())
    extra = ""
    if k % 10 == 5:
        A = (3 * Q - 19) // 11; extra = " | A in component of 0: %s" % bool(lab[A] == lab[0])
    print("k=%2d Q=%8d  0 reaches %8d  reach 0: %8d  component of 0: %8d (%.4f of Q)  components: %d%s"
          % (k, Q, fwd, bwd, scc0, scc0 / Q, n, extra))
