"""Local ranking functions for the Collatz shortcut map T.

Class searched:  V(n) = log2(n) + f(n mod 2^k),  f arbitrary real table.
Question:        what is the least density delta(k) of integers n on which
                 V(T(n)) >= V(n), minimised over all tables f?

Reduction (exact, see claude-lenses/README.md):
  n mod 2^(k+1)  <->  first k+1 parities p0..pk of the orbit   (Terras bijection)
  so the transition graph on residues mod 2^k is the binary de Bruijn graph of
  order k on parity words; the edge p0..pk goes from p0..p(k-1) to p1..pk and
  multiplies n by 3/2 (p0=1) or 1/2 (p0=0) up to a bounded additive term.
  A table f with strict decrease on all edges outside a set F exists iff F meets
  every cycle with 3^(#ones) > 2^(length).  So
      delta(k) * 2^(k+1) = min size of a set of (k+1)-bit words meeting every
                           "expanding" cycle of the de Bruijn graph.

Outputs per k: the exact minimum (CP-SAT with lazy cycle cuts), the necklace
lower bound, and the Terras stopping-time upper bound.
"""
import argparse, math, sys, time
from fractions import Fraction
import numpy as np
from ortools.sat.python import cp_model

LOG3 = math.log2(3)


def expanding(ones, length):
    return 3 ** ones > 2 ** length


def edge_weight(e):
    return LOG3 - 1 if e & 1 else -1.0


def find_expanding_cycles(k, removed, limit=400):
    """Edge-disjoint expanding cycles in the graph minus `removed` (greedy).

    Bellman-Ford for longest paths, vectorised over the two in-edges of a node.
    Returns a list of cycles, each a list of edge ids ((k+1)-bit words).
    """
    n = 1 << k
    mask = n - 1
    removed = set(removed)
    cycles = []
    alive = np.ones(2 * n, dtype=bool)
    for e in removed:
        alive[e] = False
    edges = np.arange(2 * n)
    src = edges & mask
    dst = edges >> 1
    w = np.where(edges & 1, LOG3 - 1, -1.0)
    while len(cycles) < limit:
        dist = np.zeros(n)
        pred = np.full(n, -1, dtype=np.int64)
        changed_nodes = None
        # node t has in-edges e with e>>1 == t : e = 2t and 2t+1
        for it in range(n + 1):
            cand0 = np.where(alive[0::2], dist[src[0::2]] + w[0::2], -np.inf)
            cand1 = np.where(alive[1::2], dist[src[1::2]] + w[1::2], -np.inf)
            best = np.maximum(cand0, cand1)
            which = (cand1 > cand0).astype(np.int64)
            upd = best > dist + 1e-9
            if not upd.any():
                changed_nodes = None
                break
            idx = np.nonzero(upd)[0]
            dist[idx] = best[idx]
            pred[idx] = 2 * idx + which[idx]
            changed_nodes = idx
        if changed_nodes is None:
            break
        # walk predecessors from an updated node to land on a cycle
        v = int(changed_nodes[0])
        for _ in range(n):
            v = int(src[pred[v]])
        cyc, u = [], v
        while True:
            e = int(pred[u])
            cyc.append(e)
            u = int(src[e])
            if u == v:
                break
        ones = sum(e & 1 for e in cyc)
        assert expanding(ones, len(cyc)), (ones, len(cyc))
        cycles.append(cyc)
        for e in cyc:
            alive[e] = False
    return cycles


def necklace_cycles(k, extra=0):
    """Closed walks from primitive expanding necklaces of length <= k+1+extra.

    For L <= k+1 these are simple cycles.  Longer ones are closed walks; a set
    meeting every expanding cycle must meet every expanding closed walk, so the
    cuts stay valid and only speed up the search.
    """
    out = []
    K = k + 1
    for L in range(1, K + 1 + extra):
        for word in range(1 << L):
            ones = bin(word).count("1")
            if not expanding(ones, L):
                continue
            rots = [((word >> i) | (word << (L - i))) & ((1 << L) - 1) for i in range(L)]
            if word != min(rots) or len(set(rots)) != L:
                continue  # canonical rotation, primitive only
            bits = [(word >> i) & 1 for i in range(L)]
            cyc = []
            for start in range(L):
                e = 0
                for j in range(K):
                    e |= bits[(start + j) % L] << j
                cyc.append(e)
            out.append(sorted(set(cyc)))
    return out


def stopping_set(k):
    """(k+1)-words all of whose nonempty prefixes are expanding (Terras)."""
    K = k + 1
    out = []
    for e in range(1 << K):
        ones, ok = 0, True
        for j in range(K):
            ones += (e >> j) & 1
            if not expanding(ones, j + 1):
                ok = False
                break
        if ok:
            out.append(e)
    return out


def necklace_lower_bound(k):
    """Number of cyclic classes of (k+1)-words that are expanding."""
    K = k + 1
    seen, count = set(), 0
    for word in range(1 << K):
        if word in seen:
            continue
        rots = {((word >> i) | (word << (K - i))) & ((1 << K) - 1) for i in range(K)}
        seen |= rots
        if expanding(bin(word).count("1"), K):
            count += 1
    return count


def solve_exact(k, time_limit=600, verbose=False, extra=0):
    n_edges = 1 << (k + 1)
    cuts = necklace_cycles(k, extra)
    t0 = time.time()
    rounds = 0
    while True:
        rounds += 1
        model = cp_model.CpModel()
        x = [model.NewBoolVar(f"x{e}") for e in range(n_edges)]
        for cyc in cuts:
            model.AddBoolOr([x[e] for e in cyc])
        model.Minimize(sum(x))
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = time_limit
        solver.parameters.num_workers = 4
        status = solver.Solve(model)
        if status != cp_model.OPTIMAL:
            return None, None, rounds, f"cover not solved to optimality ({solver.StatusName(status)})"
        removed = [e for e in range(n_edges) if solver.Value(x[e])]
        new = find_expanding_cycles(k, removed)
        if verbose:
            print(f"  k={k} round {rounds}: cover {len(removed)}, cuts {len(cuts)}, new {len(new)}, {time.time()-t0:.0f}s", file=sys.stderr)
        if not new:
            return len(removed), removed, rounds, "optimal"
        cuts.extend(new)


def potential(k, removed, margin=1e-4):
    """Heights h on parity words with h(t) >= h(s) + w + margin off `removed`.

    Then V = log2(n) - h drops by at least `margin` on every other edge, up to
    the additive term of the odd step (log2(1 + 1/(3n)), below margin for
    n > 5000).  The margin must be smaller than the least deficit per step of
    the non-expanding cycles; 1e-4 is safe for the windows used here.
    """
    n = 1 << k
    mask = n - 1
    removed = set(removed)
    dist = [0.0] * n
    for _ in range(n + 1):
        ch = False
        for e in range(2 * n):
            if e in removed:
                continue
            s, t = e & mask, e >> 1
            d = dist[s] + edge_weight(e) + margin
            if d > dist[t] + 1e-12:
                dist[t] = d
                ch = True
        if not ch:
            break
    else:
        raise ValueError("expanding cycle remains")
    return dist  # longest-path heights; V = log2 n - dist is nonincreasing


def parity_word(r, K):
    """First K parities of the T-orbit of r (depends only on r mod 2^K)."""
    w = 0
    for j in range(K):
        if r & 1:
            w |= 1 << j
            r = (3 * r + 1) // 2
        else:
            r //= 2
    return w


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--kmax", type=int, default=9)
    ap.add_argument("--kmin", type=int, default=1)
    ap.add_argument("--exact-kmax", type=int, default=9)
    ap.add_argument("--extra", type=int, default=0, help="seed cuts from necklaces up to length k+1+extra")
    ap.add_argument("--time-limit", type=float, default=900)
    ap.add_argument("--show", type=int, default=0, help="print optimal set for this k")
    ap.add_argument("-v", action="store_true")
    a = ap.parse_args()
    print("k,edges,necklace_lb,exact_min,terras_ub,exact_density,terras_density,status")
    for k in range(a.kmin, a.kmax + 1):
        lb = necklace_lower_bound(k)
        ub = len(stopping_set(k))
        if k <= a.exact_kmax:
            opt, removed, rounds, status = solve_exact(k, a.time_limit, a.v, a.extra)
        else:
            opt, removed, status = None, None, "skipped"
        E = 1 << (k + 1)
        print(f"{k},{E},{lb},{opt if opt is not None else ''},{ub},"
              f"{'' if opt is None else f'{opt/E:.6f}'},{ub/E:.6f},{status}", flush=True)
        if removed is not None and k == a.show:
            K = k + 1
            inv = {parity_word(r, K): r for r in range(1 << K)}
            print("# optimal failing classes (parity word low-bit-first, residue mod 2^%d):" % K)
            for e in sorted(removed):
                print("#  ", format(e, f"0{K}b")[::-1], inv[e])


if __name__ == "__main__":
    main()
