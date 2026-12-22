"""Search for runaway certificates on the apparent growers.

Fixed-period form (the analogue of a Busy Beaver translated cycler): words
u, v, w (low bits first) and a period p with
        F^p(u v^k w) = u v^(k+1) w      for every k >= K.
Then the orbit of u v^K w is unbounded.  The identity is proved for all k by
running p scanners in series symbolically: after u (and a few copies of v)
the joint scanner state returns to itself across v, so the image of
u v^k w is A' B'^k C' for fixed words, and equality of two such families
with equal block length follows from the cases k = 0 and k = 1.

Variable-period form (a Busy Beaver bouncer: the time between repeats grows
by a constant): only detected and reported here, not proved.

Usage: bounce.py CODE LO HI TICKS MAXP [WORKERS]
"""
import sys, json, time
import numpy as np
from mach import rows_of, tick, comp_init, comp_step


def word(x, n):
    return [(x >> i) & 1 for i in range(n)]


def val(bits):
    return sum(b << i for i, b in enumerate(bits))


def feed(rows, cs, bits):
    out = []
    for b in bits:
        cs, o = comp_step(rows, cs, b)
        if o is not None:
            out.append(o)
    return cs, out


def prove_fixed(rows, u, v, w, p):
    """Try to prove F^p(u v^k w) = u v^(k+1) w for all k >= K.  u, v, w are
    bit lists.  Returns K or None."""
    A = list(u)
    cs, EA = feed(rows, comp_init(p), A)
    seen = {}
    K = 0
    # absorb copies of v until all layers have started and the state repeats
    while True:
        if len(A) >= p and -1 not in cs:
            if cs in seen:
                break
            seen[cs] = K
        cs, e = feed(rows, cs, v)
        A += v; EA += e; K += 1
        if K > 3 ** min(p, 12) + p + 5 or K > 5000:
            return None
    first = seen[cs]
    m = K - first                         # state period in copies of v
    # restart at `first` copies, block B = v^m, one claim per residue
    A = list(u) + v * first
    for r in range(m):
        Ar = A + v * r
        B = v * m
        cs, EA = feed(rows, comp_init(p), Ar)
        cs1, EB = feed(rows, cs, B)
        if cs1 != cs or len(EB) != len(B):
            return None
        def image(k):
            c2, e = feed(rows, cs, list(w) + [0] * (3 * p + 3))
            return val(EA + EB * k + e)
        for k in (0, 1):
            if image(k) != val(Ar + B * k + v + list(w)):
                return None
    return first


def insertions(a, b):
    """All (i, d) with b = a with d bits inserted at position i."""
    d = b.bit_length() - a.bit_length()
    if d <= 0:
        return []
    low = a ^ b
    lcp = (low & -low).bit_length() - 1 if low else a.bit_length()
    j = ((a << d) ^ b).bit_length()
    return [(i, d) for i in range(max(0, j - d), min(lcp, a.bit_length()) + 1)]


def scan(args):
    code, x0, ticks, maxp, maxc = args
    rows = rows_of(code)
    X = [x0]
    seen = {x0}
    for _ in range(ticks):
        y = tick(rows, X[-1])
        if y in seen:                  # the orbit repeats: nothing to prove
            return []
        seen.add(y)
        X.append(y)
        if y.bit_length() > 6000:
            break
    tried = set()
    n = len(X)
    W = np.array([x.bit_length() for x in X], dtype=np.int64)
    hits = []
    budget = 20000
    for cinc in range(0, maxc + 1):
      for p in range(1, (maxp if cinc == 0 else maxp // 4) + 1):
        o1, o2, o3 = p, 2 * p + cinc, 3 * p + 3 * cinc
        if o3 + 1 >= n:
            break
        m = n - o3
        d1 = W[o1:o1 + m] - W[:m]
        d2 = W[o2:o2 + m] - W[o1:o1 + m]
        d3 = W[o3:o3 + m] - W[o2:o2 + m]
        for t in np.nonzero((d1 > 0) & (d1 == d2) & (d2 == d3))[0]:
            t = int(t)
            budget -= 1
            if budget < 0:
                return hits
            a, b, c = X[t], X[t + o1], X[t + o2]
            for (i, d) in insertions(a, b):
                u = a & ((1 << i) - 1)
                v = (b >> i) & ((1 << d) - 1)
                wv = a >> i
                if (c == u | (v << i) | (v << (i + d)) | (wv << (i + 2 * d)) and
                        X[t + o3] == u | (v << i) | (v << (i + d)) | (v << (i + 2 * d))
                        | (wv << (i + 3 * d))):
                    if (p, cinc, u, v, i, d) in tried:
                        break
                    tried.add((p, cinc, u, v, i, d))
                    ub, vb, wb = word(u, i), word(v, d), word(wv, wv.bit_length())
                    K = prove_fixed(rows, ub, vb, wb, p) if cinc == 0 else None
                    hits.append({"code": code, "x0": x0, "t": t, "p": p, "grow": cinc, "u": ub,
                                 "v": vb, "w": wb, "proved_from_k": K})
                    if K is not None:
                        return hits
                    break
    return hits


def main():
    code, lo, hi, ticks, maxp = map(int, sys.argv[1:6])
    workers = int(sys.argv[6]) if len(sys.argv) > 6 else 1
    maxc = 24
    jobs = [(code, x, ticks, maxp, maxc) for x in range(lo, hi)]
    t0 = time.time()
    if workers > 1:
        import multiprocessing as mp
        it = mp.Pool(workers).imap_unordered(scan, jobs, chunksize=64)
    else:
        it = map(scan, jobs)
    shaped = proved = 0
    for hits in it:
        for h in hits:
            shaped += 1
            if h["proved_from_k"] is not None:
                proved += 1
                print("PROVED", json.dumps(h), flush=True)
            elif shaped <= 20:
                print("SHAPE", json.dumps(h), flush=True)
    print(f"DONE code={code} starts=[{lo},{hi}) ticks={ticks} maxp={maxp} "
          f"shapes={shaped} proved={proved} seconds={time.time()-t0:.0f}", flush=True)


if __name__ == "__main__":
    main()
