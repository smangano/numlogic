"""Exact test of a weighted window count for 315 (follow-up to window_count_315.py).

Claim under test, for a window length k >= 10, a gap n and weights w:
    Phi(F^n(y)) <= Phi(y)   for every y in the class C = {y in F^2(N) : longest zero run <= 8},
where Phi(x) = sum over bit positions of w(the k bits of x starting there), w(0..0) = 0.

The graph.  Stack 2 + n scanners in lockstep (each drops its first emitted bit) and keep the last
k - 1 bits of y = F^2(x') and of z = F^n(y).  A state is (scanner states, y buffer, z buffer); an
edge reads one bit of x'.  An edge is illegal when it makes y show a 1 above nine zeros.  Each edge
completes at most one window of y and one of z.  A word x' is a path from the start to the quiet
sink (all scanners in state 1, both buffers zero), and along it
    sum of w(z windows) - w(y windows)  =  Phi(F^n(y)) - Phi(y).
Nothing is abstracted: every path is a real integer, top end included.

Two ways to decide it.

  whole   One linear program over the weights and one price h per state:
              h(v) >= w(z window) - w(y window) + h(next)   on every edge,   h(sink) = 0,  h(start) <= 0.
          It is feasible exactly when some weights between 1 and WMAX make the count never rise
          on the class.  Solved with the HiGHS interior-point method (floating point).

  rounds  A linear program proposes weights; value iteration over the graph looks for a path or a
          cycle on which the count rises; each one found is a real word (replayed here against the
          plain tick) and is added to the program.  Ends with PASS, or INFEASIBLE with named words.

Run:  python claude/review/checks/window_count_exact_315.py K GAP whole
      python claude/review/checks/window_count_exact_315.py K GAP rounds [ROUNDS]     (numpy and scipy)
"""
import os
import sys
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csr_matrix

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cycles_315 import F, T, Z
from window_count_315 import constraints, counts, starts

J = 2            # y ranges over F^J(N)
TOL = 1e-6
WMAX = 10000
NEG = -1e18


def tuple_automaton(m):
    """Reachable state tuples of m stacked scanners, start-up included.
    Returns next tuple, kept y bit (-1 if none) and kept z bit for each (tuple, input bit)."""
    start = (0,) + (None,) * (m - 1) + (False,)
    ids, order, table = {start: 0}, [start], []
    i = 0
    while i < len(order):
        s = order[i]
        row = []
        for b in (0, 1):
            new, bit, ybit, zbit, zstarted = list(s[:m]), b, -1, -1, s[m]
            if J == 0:
                ybit = b
            for a in range(m):
                if s[a] is None:
                    new[a] = 0            # the bit that reached this scanner is its dropped first bit
                    break
                q2, o = T[s[a], bit]
                new[a] = q2
                if a == J - 1 and (s[a + 1] is not None if a + 1 < m else s[m]):
                    ybit = o
                if a == m - 1:
                    if s[m]:
                        zbit = o
                    zstarted = True
                bit = o
            t = tuple(new) + (zstarted,)
            if t not in ids:
                ids[t] = len(order)
                order.append(t)
            row.append((ids[t], ybit, zbit))
        table.append(row)
        i += 1
    arr = np.array(table, dtype=np.int64)          # [tuple, bit, (next, ybit, zbit)]
    sink = ids[(1,) * m + (True,)]
    return arr[:, :, 0], arr[:, :, 1], arr[:, :, 2], sink


def buffer_tables(k):
    """Buffers hold the last <= k-1 bits with a leading sentinel 1.  NB = buffer after a new bit,
    WIN = the k-bit window completed by that bit (-1 if the buffer was not yet full),
    RUN9 = the nine most recent bits are all zero."""
    K1 = k - 1
    NB = np.zeros((1 << k, 2), dtype=np.int64)
    WIN = -np.ones((1 << k, 2), dtype=np.int64)
    RUN9 = np.zeros(1 << k, dtype=bool)
    for v in range(1, 1 << k):
        ln = v.bit_length() - 1
        bits = v - (1 << ln)
        for b in (0, 1):
            if ln < K1:
                NB[v, b] = (1 << (ln + 1)) | bits | (b << ln)
            else:
                w = bits | (b << K1)
                WIN[v, b] = w
                NB[v, b] = (1 << K1) | (w >> 1)
        RUN9[v] = ln >= 9 and (bits >> (ln - 9)) == 0
    return NB, WIN, RUN9


def build(k, n, log=print):
    t0 = time.time()
    m = J + n
    TN, TY, TZ, sink_t = tuple_automaton(m)
    NB, WIN, RUN9 = buffer_tables(k)
    mask = (1 << k) - 1

    def step(S, b):
        tid, yb, zb = S >> (2 * k), (S >> k) & mask, S & mask
        ybit, zbit = TY[tid, b], TZ[tid, b]
        legal = ~((ybit == 1) & RUN9[yb])
        y1, z1 = np.maximum(ybit, 0), np.maximum(zbit, 0)
        yw = np.where(ybit >= 0, WIN[yb, y1], -1)
        zw = np.where(zbit >= 0, WIN[zb, z1], -1)
        yb2 = np.where(ybit >= 0, NB[yb, y1], yb)
        zb2 = np.where(zbit >= 0, NB[zb, z1], zb)
        return (TN[tid, b] << (2 * k)) | (yb2 << k) | zb2, legal, yw, zw

    start = np.int64((0 << (2 * k)) | (1 << k) | 1)
    seen = np.array([start], dtype=np.int64)
    frontier = seen
    while frontier.size:
        new = []
        for b in (0, 1):
            S2, legal, _, _ = step(frontier, b)
            new.append(S2[legal])
        cand = np.unique(np.concatenate(new))
        pos = np.searchsorted(seen, cand)
        pos[pos == seen.size] = 0
        cand = cand[seen[pos] != cand]
        seen = np.union1d(seen, cand)
        frontier = cand
    N = seen.size
    nxt = np.zeros((2, N), dtype=np.int32)
    ok = np.zeros((2, N), dtype=bool)
    yw = np.zeros((2, N), dtype=np.int32)
    zw = np.zeros((2, N), dtype=np.int32)
    for b in (0, 1):
        S2, legal, y, z = step(seen, b)
        idx = np.searchsorted(seen, S2)
        idx[~legal] = 0
        nxt[b], ok[b], yw[b], zw[b] = idx, legal, y, z
    s_id = int(np.searchsorted(seen, start))
    sink = int(np.searchsorted(seen, np.int64((sink_t << (2 * k)) | (1 << (k + k - 1)) | (1 << (k - 1)))))
    assert nxt[0, sink] == sink and ok[0, sink] and yw[0, sink] == 0 and zw[0, sink] == 0
    alive = np.zeros(N, dtype=bool)
    alive[sink] = True
    while True:
        new = alive | (ok[0] & alive[nxt[0]]) | (ok[1] & alive[nxt[1]])
        if (new == alive).all():
            break
        alive = new
    for b in (0, 1):
        ok[b] &= alive & alive[nxt[b]]
    log("graph for k=%d, gap %d: %d scanner tuples, %d states, %d can still reach the sink, %d edges (%.0fs)"
        % (k, n, TN.shape[0], N, int(alive.sum()), int(ok.sum()), time.time() - t0))
    return dict(k=k, n=n, N=N, nxt=nxt, ok=ok, yw=yw, zw=zw, start=s_id, sink=sink, alive=alive)


def walk(G, bits):
    """Follow the input bits from the start; return the state reached and the window row, or None if illegal."""
    v, row = G["start"], {}
    for b in bits:
        if not G["ok"][b, v]:
            return None, None
        for win, sign in ((int(G["zw"][b, v]), 1), (int(G["yw"][b, v]), -1)):
            if win > 0:
                row[win] = row.get(win, 0) + sign
        v = int(G["nxt"][b, v])
    return v, {a: c for a, c in row.items() if c}


def true_row(x, k, n):
    """counts(F^n(y)) - counts(y) for y = F^J(x), by the plain tick."""
    y = x
    for _ in range(J):
        y = F(y)
    z = y
    for _ in range(n):
        z = F(z)
    d = counts(z, k)
    for a, c in counts(y, k).items():
        d[a] = d.get(a, 0) - c
    return y, {a: c for a, c in d.items() if c}


def validate(G, trials=3000, seed=5):
    """The graph against the plain tick on random words: legality and the full window row."""
    import random
    rng = random.Random(seed)
    k, n, legal = G["k"], G["n"], 0
    for _ in range(trials):
        nb = rng.randrange(1, 90)
        x = rng.getrandbits(nb) | 1 << (nb - 1)
        if rng.random() < 0.5:                       # bias towards words that are in the class
            for _ in range(rng.randrange(0, 12)):
                x = F(x)
        bits = [(x >> i) & 1 for i in range(x.bit_length())] + [0] * (k + n + J + 12)
        v, row = walk(G, bits)
        y, want = true_row(x, k, n)
        if Z(y) > 8 if y else False:
            assert v is None, x
            continue
        assert v == G["sink"] and row == want, x
        legal += 1
    return legal


def value_iteration(G, w, rounds=3000):
    """h[v] = largest total cost of a path from v to the sink (over paths of at most `rounds` edges)."""
    wx = np.concatenate([w, [0.0]])                  # index -1 (no window) costs nothing
    c = [np.where(G["ok"][b], wx[G["zw"][b]] - wx[G["yw"][b]], NEG) for b in (0, 1)]
    h = np.full(G["N"], NEG)
    h[G["sink"]] = 0.0
    for it in range(rounds):
        a0 = c[0] + h[G["nxt"][0]]
        a1 = c[1] + h[G["nxt"][1]]
        hn = np.maximum(np.maximum(a0, a1), NEG)
        hn[G["sink"]] = max(hn[G["sink"]], 0.0)
        delta = float(np.max(hn - h))
        h = hn
        if delta < 1e-9:
            return h, (a1 > a0), True, it + 1
    return h, (a1 > a0), False, rounds


def find_cuts(G, w, h, polbit, limit=400):
    """Cycles of the greedy policy with positive cost, and the greedy path from the start."""
    N, alive = G["N"], G["alive"]
    idx = np.arange(N)
    pol = np.where(polbit, G["nxt"][1], G["nxt"][0]).astype(np.int64)
    pol[~alive] = idx[~alive]
    ptr = pol.copy()
    for _ in range(int(np.ceil(np.log2(N))) + 1):
        ptr = ptr[ptr]
    on_cycle = np.unique(ptr[alive])
    cuts, visited = [], set()
    wx = np.concatenate([w, [0.0]])
    for u in on_cycle.tolist():
        if u in visited or u == G["sink"]:
            continue
        v, row, cost, bits = u, {}, 0.0, []
        while True:
            visited.add(v)
            b = int(polbit[v])
            bits.append(b)
            zwin, ywin = int(G["zw"][b, v]), int(G["yw"][b, v])
            cost += wx[zwin] - wx[ywin]
            for win, sign in ((zwin, 1), (ywin, -1)):
                if win > 0:
                    row[win] = row.get(win, 0) + sign
            v = int(pol[v])
            if v == u:
                break
        if cost > TOL:
            cuts.append((cost / len(bits), {a: c for a, c in row.items() if c}, ("cycle", u, bits)))
    cuts.sort(key=lambda t: -t[0])
    cuts = cuts[:limit]
    # greedy path from the start
    v, bits, seen = G["start"], [], {}
    while v != G["sink"] and v not in seen and len(bits) < 100000:
        seen[v] = len(bits)
        b = int(polbit[v])
        bits.append(b)
        v = int(pol[v])
    if v == G["sink"] and h[G["start"]] > TOL:
        _, row = walk(G, bits + [0] * 4)
        cuts.append((float(h[G["start"]]), row, ("path", G["start"], bits)))
    return cuts


def path_to(G, target):
    """Input bits of a shortest path from the start to `target` (breadth-first search)."""
    N = G["N"]
    prev = np.full(N, -1, dtype=np.int64)
    pbit = np.zeros(N, dtype=np.int8)
    prev[G["start"]] = G["start"]
    frontier = np.array([G["start"]], dtype=np.int64)
    while frontier.size and prev[target] < 0:
        nf = []
        for b in (0, 1):
            src = frontier[G["ok"][b, frontier]]
            dst = G["nxt"][b, src].astype(np.int64)
            fresh = prev[dst] < 0
            dst, src = dst[fresh], src[fresh]
            dst, first = np.unique(dst, return_index=True)
            prev[dst] = src[first]
            pbit[dst] = b
            nf.append(dst)
        frontier = np.concatenate(nf) if nf else np.array([], dtype=np.int64)
    bits, v = [], target
    while v != G["start"]:
        bits.append(int(pbit[v]))
        v = int(prev[v])
    return bits[::-1]


def witness(G, cut):
    """A real integer for a cut: the path word, or prefix + cycle^m; checked against the plain tick."""
    kind, u, bits = cut[2]
    k, n = G["k"], G["n"]
    out = []
    reps = (0,) if kind == "path" else (1, 2, 3)
    prefix = [] if kind == "path" else path_to(G, u)
    for m in reps:
        word = prefix + bits * m if kind == "cycle" else bits
        x = sum(b << i for i, b in enumerate(word))
        v, row = walk(G, word + [0] * (k + n + J + 12))
        y, want = true_row(x, k, n)
        if v is None:                      # the zero tail was illegal for this m; skip it
            continue
        assert v == G["sink"] and row == want and Z(y) <= 8
        out.append((x, row))
    return out


def solve(rows, k):
    K = 1 << k
    r, c, v = [], [], []
    for i, row in enumerate(rows):
        for a, cnt in row.items():
            r.append(i)
            c.append(a)
            v.append(cnt)
    A = csr_matrix((v, (r, c)), shape=(len(rows), K))
    res = linprog(np.ones(K), A_ub=A, b_ub=np.zeros(len(rows)), bounds=[(0, 0)] + [(1, WMAX)] * (K - 1), method="highs")
    if res.status not in (0, 2):                     # only status 2 means infeasible
        raise RuntimeError("solver status %d: %s" % (res.status, res.message))
    return (res.x if res.status == 0 else None), A


def whole_graph(G, log):
    """One program over weights and state prices for the whole graph."""
    k = G["k"]
    K = 1 << k
    alive = G["alive"]
    NA = int(alive.sum())
    idx = -np.ones(G["N"], dtype=np.int64)
    idx[alive] = np.arange(NA)
    rows, cols, vals, r0 = [], [], [], 0
    for b in (0, 1):
        src = np.nonzero(G["ok"][b])[0]
        if b == 0:
            src = src[src != G["sink"]]           # the sink's own loop costs nothing
        dst = G["nxt"][b, src]
        e = np.arange(src.size) + r0
        for win, sign in ((G["zw"][b, src], 1.0), (G["yw"][b, src], -1.0)):
            m = win > 0
            rows.append(e[m])
            cols.append(win[m])
            vals.append(np.full(int(m.sum()), sign))
        rows += [e, e]
        cols += [K + idx[dst], K + idx[src]]
        vals += [np.ones(src.size), -np.ones(src.size)]
        r0 += src.size
    A = coo_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(r0, K + NA)).tocsr()
    bounds = [(0, 0)] + [(1, WMAX)] * (K - 1) + [(None, None)] * NA
    bounds[K + idx[G["sink"]]] = (0, 0)
    bounds[K + idx[G["start"]]] = (None, 0)
    log("whole-graph program: %d variables, %d rows, %d nonzeros" % (K + NA, r0, A.nnz))
    res = linprog(np.zeros(K + NA), A_ub=A, b_ub=np.zeros(r0), bounds=bounds, method="highs-ipm")
    if res.status == 2:
        log("INFEASIBLE: no weights between 1 and %d make the %d-bit count never rise over %d ticks" % (WMAX, k, G["n"]))
    elif res.status == 0:
        w = res.x[:K]
        log("FEASIBLE (floating point): largest weight %.3f, worst edge violation %.2e" % (w.max(), float((A @ res.x).max())))
        np.save("/tmp/weights_315_k%d_n%d.npy" % (k, G["n"]), w)
    else:
        log("solver status %d: %s" % (res.status, res.message[:100]))


def main():
    k, n = int(sys.argv[1]), int(sys.argv[2])
    mode = sys.argv[3] if len(sys.argv) > 3 else "whole"
    max_rounds = int(sys.argv[4]) if len(sys.argv) > 4 else 30
    t0 = time.time()

    def log(msg):
        print("[%5.0fs] %s" % (time.time() - t0, msg), flush=True)

    G = build(k, n, log)
    log("graph agrees with the plain tick on %d random words in the class" % validate(G))
    if mode == "whole":
        whole_graph(G, log)
        return
    A = constraints(k, n, starts())
    sample = [dict(zip(A.indices[A.indptr[i]:A.indptr[i + 1]].tolist(), A.data[A.indptr[i]:A.indptr[i + 1]].tolist()))
              for i in range(A.shape[0])]
    keys = {tuple(sorted(r.items())) for r in sample}
    log("sampled comparisons: %d" % len(sample))
    w, _ = solve(sample, k)
    if w is None:
        log("INFEASIBLE on the sample alone")
        return
    active = set(np.nonzero(A @ w > -1e-6)[0].tolist())
    log("first weights: largest %.2f; %d sampled comparisons are tight and stay in the program" % (w.max(), len(active)))
    cuts_all, witnesses = [], []
    for rnd in range(1, max_rounds + 1):
        h, polbit, converged, its = value_iteration(G, w)
        cuts = find_cuts(G, w, h, polbit)
        log("round %d: value iteration %s after %d sweeps; best start-to-sink cost %.6f; %d rising paths or cycles"
            % (rnd, "converged" if converged else "did NOT converge", its, h[G["start"]], len(cuts)))
        if not cuts and converged and h[G["start"]] <= TOL:
            log("PASS (floating point): no word in the class raises the count; largest weight %.3f, %d cuts used"
                % (w.max(), len(cuts_all)))
            np.save("/tmp/weights_315_k%d_n%d.npy" % (k, n), w)
            return
        if not cuts:
            log("no cut found although not converged; stopping")
            return
        added = 0
        for cut in cuts:
            key = tuple(sorted(cut[1].items()))
            if key in keys:
                continue
            keys.add(key)
            if added < 3:
                for x, row in witness(G, cut)[:1]:
                    witnesses.append((rnd, cut[2][0], x, cut[0]))
            cuts_all.append(cut[1])
            added += 1
        if not added:
            log("all cuts were already in the program (tolerance stall); stopping")
            return
        while True:
            w, _ = solve([sample[i] for i in sorted(active)] + cuts_all, k)
            if w is None:
                log("INFEASIBLE after round %d: no weights between 1 and %d exist for %d-bit windows %d ticks apart"
                    % (rnd, WMAX, k, n))
                for r_, kind, x, c in witnesses[-6:]:
                    log("  witness from round %d (%s, cost per edge %.4f): x' = %d" % (r_, kind, c, x))
                return
            viol = set(np.nonzero(A @ w > 1e-7)[0].tolist()) - active
            if not viol:
                break
            active |= viol
        log("  added %d new comparisons; program has %d sampled and %d exact rows; largest weight %.2f"
            % (added, len(active), len(cuts_all), w.max()))
    log("round limit reached without a verdict")


if __name__ == "__main__":
    main()
