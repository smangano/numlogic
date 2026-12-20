"""Are the two certified speeds for 315 improvable by larger windows or deeper images?

Board 2026-12-20 23:02 UTC (PR 23) certifies, on an escaping orbit with longest zero run <= 8,
  bottom: at most 6 ticks per permanently settled base-4 digit (t - 6p <= 11), and
  top:    at most one new bit every two ticks.
This script rebuilds both window graphs from the scanner table and shows that each bound is
attained by an explicit cycle of the abstraction, also with larger windows and also when the
windows are restricted to factors of the deeper images S_j = F^j(N).

Bottom graph: vertices are the low k bits.  A tick reads one more bit above the window.
"Risk" words can reach a multiple of four by ticks; the others are safe, and from a safe
word the low base-4 digit may be deleted (two fresh bits enter at the top).
Top graph: vertices are the top k bits; the scanner state entering the window is free.

Run:  python3 -B claude/review/checks/speeds_315.py          (k = 12 and 14, about a minute)
      python3 -B claude/review/checks/speeds_315.py 16       (adds 16-bit windows)
Needs numpy.
"""
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "machines"))
from show import dec, step

T = dec(315, 3)
NEXT = np.array([T[q, b][0] for q in range(3) for b in range(2)], dtype=np.int64)
OUT = np.array([T[q, b][1] for q in range(3) for b in range(2)], dtype=np.int64)
NEG = -10**12


def low_tick(u, k):
    """Low k bits of F(u) for an array u; uses input bits 0..k only."""
    q = np.zeros_like(u)
    out = np.zeros_like(u)
    for i in range(k + 1):
        idx = 2 * q + ((u >> i) & 1)
        if i > 0:
            out |= OUT[idx] << (i - 1)
        q = NEXT[idx]
    return out


def short_runs(x, bits, run=9):
    """True where the `bits`-bit word x has no `run` consecutive zeros."""
    z = ~x & ((1 << bits) - 1)
    acc = z.copy()
    for i in range(1, run):
        acc &= z >> i
    return acc == 0


def reach(j):
    """State tuples of j stacked scanners reachable after every scanner has started."""
    seen, frontier = set(), {(0,) + (None,) * (j - 1)}
    while frontier:
        nxt = set()
        for s in frontier:
            for b in (0, 1):
                out, bb = [], b
                for q in s:
                    if q is None:
                        out.append(0)
                        break
                    q2, bb = T[q, bb]
                    out.append(q2)
                out = tuple(out + [None] * (j - len(out)))
                if out not in seen:
                    seen.add(out)
                    nxt.add(out)
        frontier = nxt
    return sorted(s for s in seen if None not in s)


def factors(j, m):
    """Boolean array over m-bit words: words that occur as m consecutive bits of some F^j(x)
    (zero padding above the top bit included)."""
    v = np.arange(1 << m, dtype=np.int64)
    hit = np.zeros(1 << m, dtype=bool)
    for tup in reach(j):
        qs = [np.full(v.size, q, dtype=np.int64) for q in tup]
        out = np.zeros(v.size, dtype=np.int64)
        for i in range(m):
            b = (v >> i) & 1
            for a in range(j):
                idx = 2 * qs[a] + b
                b = OUT[idx]
                qs[a] = NEXT[idx]
            out |= b << i
        hit[out] = True
    return hit


def bottom(k, j=0):
    """Bottom window graph on k bits; j > 0 restricts windows to (k+1)-bit factors of S_j."""
    M = 1 << k
    r = np.arange(M, dtype=np.int64)
    wide = short_runs(np.arange(2 * M, dtype=np.int64), k + 1)
    if j:
        wide &= factors(j, k + 1)
    legal = np.zeros(M, dtype=bool)
    idx = np.nonzero(wide)[0]
    legal[idx & (M - 1)] = True
    legal[idx >> 1] = True
    legal &= short_runs(r, k)
    tgt, ok = [], []
    for b in (0, 1):
        u = r + b * M
        v = low_tick(u, k)
        tgt.append(v)
        ok.append(legal & wide[u] & legal[v])
    risk = legal & (r % 4 == 0)
    while True:
        new = risk | (ok[0] & risk[tgt[0]]) | (ok[1] & risk[tgt[1]])
        if (new == risk).all():
            break
        risk = new
    safe = legal & ~risk
    child = [(r >> 2) + d * (M >> 2) for d in range(4)]
    cok = [safe & legal[c] for c in child]
    return dict(k=k, M=M, legal=legal, risk=risk, safe=safe, tgt=tgt, ok=ok, child=child, cok=cok)


def prices(G, p, q, cap=None):
    """Least P >= 0 with P[r] >= q + P[s] on ticks from risk words and P[r] >= -p + P[s] on
    deletions.  It exists exactly when every cycle has ticks/deletions <= p/q.  Returns None
    when the iteration passes `cap` (then a cycle with a larger ratio is present)."""
    P = np.zeros(G["M"], dtype=np.int64)
    cap = cap or 256 * (p + q)
    while True:
        best = np.zeros(G["M"], dtype=np.int64)
        for b in (0, 1):
            best = np.maximum(best, np.where(G["risk"] & G["ok"][b], q + P[G["tgt"][b]], NEG))
        for d in range(4):
            best = np.maximum(best, np.where(G["cok"][d], -p + P[G["child"][d]], NEG))
        new = np.maximum(P, best)
        if (new == P).all():
            return P
        P = new
        if P.max() > cap:
            return None


def tight_cycle(succ):
    """A cycle in a graph given as {vertex: [(next, label), ...]}, after pruning dead ends."""
    alive, changed = set(succ), True
    while changed:
        changed = False
        for r in list(alive):
            if not any(v in alive for v, _ in succ[r]):
                alive.discard(r)
                changed = True
    if not alive:
        return None
    r, path, seen = min(alive), [], {}
    while r not in seen:
        seen[r] = len(path)
        v, lab = next((v, lab) for v, lab in succ[r] if v in alive)
        path.append((r, lab))
        r = v
    return path[seen[r]:]


def bottom_report(k, j):
    t0 = time.time()
    G = bottom(k, j)
    P = prices(G, 6, 1)
    assert P is not None, "six ticks per digit is not certified"
    succ = {}
    for b in (0, 1):
        for r in np.nonzero(G["risk"] & G["ok"][b] & (P == 1 + P[G["tgt"][b]]))[0]:
            succ.setdefault(int(r), []).append((int(G["tgt"][b][r]), "tick"))
    for d in range(4):
        for r in np.nonzero(G["cok"][d] & (P == -6 + P[G["child"][d]]))[0]:
            succ.setdefault(int(r), []).append((int(G["child"][d][r]), "delete"))
    cyc = tight_cycle(succ)
    ticks = sum(lab == "tick" for _, lab in cyc) if cyc else 0
    dels = sum(lab == "delete" for _, lab in cyc) if cyc else 0
    # replay the cycle against the graph itself
    if cyc:
        for (r, lab), (s, _) in zip(cyc, cyc[1:] + cyc[:1]):
            if lab == "tick":
                assert G["risk"][r] and any(G["ok"][b][r] and G["tgt"][b][r] == s for b in (0, 1))
            else:
                assert any(G["cok"][d][r] and G["child"][d][r] == s for d in range(4))
    print("  %2d-bit windows, %-22s legal %6d, risk %6d, safe %6d; prices 0..%d certify 6 ticks per digit; "
          "a cycle of the graph has %d ticks and %d deletions (%.0fs)"
          % (k, "factors of S_%d:" % j if j else "no nine zeros:", G["legal"].sum(), G["risk"].sum(), G["safe"].sum(),
             P.max(), ticks, dels, time.time() - t0), flush=True)
    return G, cyc


def top_graph(k):
    """Top k bits (leading one at bit k-1).  For each scanner state entering the window: the
    next top window and whether the word grew by one bit."""
    n = 1 << (k - 1)
    w = np.arange(n, dtype=np.int64) + n
    legal = short_runs(w, k)
    res = []
    for s in range(3):
        q = np.full(n, s, dtype=np.int64)
        raw = np.zeros(n, dtype=np.int64)
        for i in range(k + 2):
            idx = 2 * q + ((w >> i) & 1)
            raw |= OUT[idx] << i
            q = NEXT[idx]
        grow = (raw >> (k + 1)) & 1
        new = np.where(grow == 1, raw >> 2, (raw >> 1) & ((1 << k) - 1))
        assert ((new >> (k - 1)) == 1).all()
        res.append((new - n, grow))
    return legal, res


def top_report(k):
    t0 = time.time()
    legal, res = top_graph(k)
    n = legal.size
    # potentials for growth <= 1/2 per tick: P[r] >= 2*grow - 1 + P[s]
    P = np.zeros(n, dtype=np.int64)
    while True:
        best = np.zeros(n, dtype=np.int64)
        for new, grow in res:
            best = np.maximum(best, np.where(legal & legal[new], 2 * grow - 1 + P[new], NEG))
        newP = np.maximum(P, best)
        if (newP == P).all():
            break
        P = newP
        assert P.max() < 100000
    succ = {}
    for s, (new, grow) in enumerate(res):
        for r in np.nonzero(legal & legal[new] & (P == 2 * grow - 1 + P[new]))[0]:
            succ.setdefault(int(r), []).append((int(new[r]), (s, int(grow[r]))))
    cyc = tight_cycle(succ)
    g = sum(lab[1] for _, lab in cyc)
    print("  top %2d bits: growth <= 1/2 bit per tick certified; a cycle of the graph grows %d bits in %d ticks: %s (%.0fs)"
          % (k, g, len(cyc), " -> ".join("%s[state %d%s]" % (format(r + n, "b"), lab[0], ", grows" if lab[1] else "")
                                         for r, lab in cyc[:4]), time.time() - t0), flush=True)


def real_rates(bits, n=100, seed=7):
    """Random starts followed to their two-cycle: ticks, final width and width gained."""
    import random
    from cycles_315 import F
    rng = random.Random(seed)
    front, grow, worst_front, best_grow = [], [], 9.0, 0.0
    for _ in range(n):
        x = rng.getrandbits(bits) | 1 << (bits - 1)
        y, t = x, 0
        while F(F(y)) != y:
            y = F(y)
            t += 1
        front.append(y.bit_length() / t)
        grow.append((y.bit_length() - bits) / t)
    print("  %4d-bit random starts (%d): settled bits per tick mean %.3f, least %.3f; width gained per tick mean %.3f, most %.3f"
          % (bits, n, sum(front) / n, min(front), sum(grow) / n, max(grow)), flush=True)


def block_absorption():
    """Codex's moving block (PR 23 note): h triples 012 inside the two-cycle word, followed to the cycle."""
    from cycles_315 import F
    ok, gaps = True, set()
    for L in (5, 9, 25):
        for m in (1, 2, 3, 8):
            for r in (4, 7):
                N = L + 6 * m + r
                a = ("21" * N)[:N]
                x = int(a[:L] + "012" * (2 * m) + a[L + 6 * m:], 4)
                y, t, grow = x, 0, []
                while F(F(y)) != y:
                    z = F(y)
                    t += 1
                    if z.bit_length() > y.bit_length():
                        grow.append(t)
                    y = z
                ok &= y.bit_length() - x.bit_length() == 4 * m and len(grow) == 4 * m
                gaps |= {b - a for a, b in zip(grow[::2], grow[2::2])}
    print("  moving block of h triples (24 cases, h = 2..16): the word gains exactly 2h bits: %s; "
          "ticks between successive absorbed triples: %s" % (ok, sorted(gaps)), flush=True)


def main():
    ks = [12, 14] + [int(a) for a in sys.argv[1:]]
    u = np.arange(1 << 13, dtype=np.int64)
    assert (low_tick(u, 12) == np.array([step(T, 3, int(x)) % (1 << 12) for x in u])).all()
    print("stacked scanners: reachable state tuples for S_1..S_6:", [len(reach(j)) for j in range(1, 7)])
    f13 = [int((factors(j, 13) & short_runs(np.arange(1 << 13, dtype=np.int64), 13)).sum()) for j in range(1, 7)]
    print("13-bit words without nine zeros that occur in S_1..S_6: %s of %d"
          % (f13, int(short_runs(np.arange(1 << 13, dtype=np.int64), 13).sum())))
    print("bottom (settling) graph: is six ticks per settled digit improvable?")
    for k in ks:
        for j in ((0, 2, 4, 6) if k == 12 else (0, 6)):
            G, cyc = bottom_report(k, j)
            if k == 12 and j == 6:
                print("    the cycle:", " ".join("%s%s" % (format(r, "012b"), "/" if lab == "delete" else "") for r, lab in cyc))
    print("top (growth) graph: is one bit per two ticks improvable?")
    for k in (6, 8, 10, 12, 14, 16):
        top_report(k)
    print("what real orbits do (certified: at least 1/3 settled bit and at most 1/2 new bit per tick):")
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    for bits in (128, 256, 512):
        real_rates(bits)
    block_absorption()


if __name__ == "__main__":
    main()
