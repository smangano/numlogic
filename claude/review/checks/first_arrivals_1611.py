"""Machine 1611: what an induction over first arrivals would have to tell apart.

Bad-cop review, 24 December 2026.  Run from the repository root:

    python3 -B claude/review/checks/first_arrivals_1611.py          # about 1 minute
    python3 -B claude/review/checks/first_arrivals_1611.py wide     # also every seed below 2^20, 1 more minute

Width never decreases on 1611 (lean/SmallMachineRemainder.lean), so an orbit either stalls at one width forever,
which means it enters a cycle of that width, or its width grows without bound.  "First arrival" = the first
iterate of each new width.  Three finite facts are computed here.  None of them is a proof about seed 4.

  A  Fate of every seed below 2^16 (2^20 with "wide"): trapped in a cycle, or still growing at 58 cells.
  B  The whole basin of each of the ten known fixed-width cycles, by backward search.  The scan can be undone
     bit by bit, so every word has at most two parents, and parents are never wider than the child.
  C  60,000 ticks of the orbit of 4: the gaps between first arrivals and the low cell, tested for regularity.
"""
import lzma
import math
import sys
import time
from collections import Counter

import numpy as np

sys.path.insert(0, "claude/machines")
from show import dec, step      # noqa: E402

CODE = 1611
T = dec(CODE, 3)
assert T == {(0, 0): (1, 1), (0, 1): (2, 0), (1, 0): (1, 0), (1, 1): (0, 1), (2, 0): (0, 1), (2, 1): (0, 0)}
assert all(T[(q, 0)][1] != T[(q, 1)][1] for q in range(3))        # each state emits both bits: the scan is invertible


def F(x):
    return step(T, 3, x)


# ---------------------------------------------------------------- A: fate of every small seed
def census(W, cap=58, maxt=6000):
    tab = np.zeros(3 * 256, dtype=np.uint64)
    for q in range(3):
        for byte in range(256):
            s, out = q, 0
            for i in range(8):
                s, o = T[(s, (byte >> i) & 1)]
                out |= o << i
            tab[q * 256 + byte] = out | (s << 8)

    def tick(x):
        q = np.zeros(x.shape, dtype=np.uint64)
        out = np.zeros(x.shape, dtype=np.uint64)
        for i in range(8):
            sh = np.uint64(8 * i)
            e = tab[(q << np.uint64(8)) | ((x >> sh) & np.uint64(255))]
            out |= (e & np.uint64(255)) << sh
            q = e >> np.uint64(8)
        return out >> np.uint64(1)

    def bitlen(x):
        n = np.zeros(x.shape, dtype=np.int64)
        y = x.copy()
        for s in (32, 16, 8, 4, 2, 1):
            m = y >= (np.uint64(1) << np.uint64(s))
            n[m] += s
            y[m] >>= np.uint64(s)
        return n + (y > 0)

    rng = np.random.default_rng(1)
    test = rng.integers(1, 1 << 58, size=2000, dtype=np.uint64)
    assert all(int(a) == F(int(b)) for a, b in zip(tick(test), test))
    seeds = np.arange(1, 1 << W, dtype=np.uint64)
    cur = seeds.copy()
    w0 = bitlen(cur)
    wc = w0.copy()
    stall = np.zeros(cur.shape, dtype=np.int64)
    snap = cur.copy()
    nextsnap = np.full(cur.shape, 16, dtype=np.int64)
    fate = np.zeros(cur.shape, dtype=np.int64)          # 0 running, 1 trapped, 2 reached cap
    trapword = np.zeros(cur.shape, dtype=np.uint64)
    arr50 = np.zeros(cur.shape, dtype=np.uint64)        # first word of width 50
    for t in range(1, maxt + 1):
        idx = np.nonzero(fate == 0)[0]
        if len(idx) == 0:
            break
        nx = tick(cur[idx])
        nw = bitlen(nx)
        assert (nw >= wc[idx]).all()
        grew = nw > wc[idx]
        st = np.where(grew, 0, stall[idx] + 1)
        sn, ns = snap[idx], nextsnap[idx]
        hit = (~grew) & (nx == sn) & (st > 0)             # Brent: back at a remembered word of the same width
        ref = grew | (st == ns)
        ns = np.where(grew, 16, np.where(st == ns, ns * 2, ns))
        sn = np.where(ref, nx, sn)
        snap[idx], nextsnap[idx], stall[idx], cur[idx], wc[idx] = sn, ns, st, nx, nw
        a = (nw == 50) & (arr50[idx] == 0)
        v = arr50[idx]
        v[a] = nx[a]
        arr50[idx] = v
        f = fate[idx]
        f[hit] = 1
        f[(nw >= cap) & ~hit] = 2
        fate[idx] = f
        tw = trapword[idx]
        tw[hit] = nx[hit]
        trapword[idx] = tw
    assert (fate > 0).all()
    cache, info = {}, {}
    for i in np.nonzero(fate == 1)[0]:
        tw = int(trapword[i])
        if tw not in cache:
            o = [tw]
            y = F(tw)
            while y != tw:
                o.append(y)
                y = F(y)
            cache[tw] = (min(o), len(o))
        d = info.setdefault(cache[tw], [0, -1, None])
        d[0] += 1
        h = int(wc[i] - w0[i])
        if h > d[1]:
            d[1], d[2] = h, int(seeds[i])
    growing = fate == 2
    streams = len(np.unique(arr50[growing]))
    by_width = [int(((w0 == k) & (fate == 1)).sum()) for k in range(1, W + 1)]
    return int((fate == 1).sum()), int(growing.sum()), info, streams, by_width, t


def part_a(wide):
    t0 = time.time()
    trapped, growing, info, streams, by_width, ticks = census(16)
    print(f"A. Seeds 1 to 2^16 - 1: {trapped} trapped in a cycle, {growing} still growing at 58 cells, all decided by tick {ticks}.")
    for c in sorted(info):
        n, h, s = info[c]
        print(f"   cycle through {c[0]} (width {c[0].bit_length()}, period {c[1]}): {n} seeds, at most {h} growth steps first (seed {s})")
    print(f"   distinct first words of width 50 among the growing seeds: {streams}   ({time.time() - t0:.0f}s)")
    assert (trapped, growing, streams) == (578, 64957, 412)
    assert {c: tuple(v) for c, v in info.items()} == {(2, 2): (3, 1, 1), (1154, 8): (58, 2, 265), (18446, 8): (289, 7, 157),
                                                       (73790, 8): (116, 4, 4873), (147744, 8): (112, 4, 10231)}
    if wide:
        t0 = time.time()
        trapped, growing, info, streams, by_width, ticks = census(20)
        print(f"   Seeds 1 to 2^20 - 1: {trapped} trapped, {growing} still growing at 58 cells, {streams} distinct first words of width 50.")
        print(f"   trapped seeds by seed width 1 to 20: {by_width}   ({time.time() - t0:.0f}s)")
        assert (trapped, growing, streams) == (737, 1047838, 3155)
        assert sorted((c[0], v[0]) for c, v in info.items()) == [(2, 3), (1154, 58), (18446, 289), (73790, 186), (147744, 201)]
        assert by_width[18:] == [0, 0]


# ---------------------------------------------------------------- B: whole basins by backward search
INV = {(q, T[(q, b)][1]): (b, T[(q, b)][0]) for q in range(3) for b in range(2)}
QUIET = [q for q in range(3) if T[(q, 0)] == (q, 0)]


def parents(y):
    out = []
    for o0 in (0, 1):                       # the dropped output bit
        q, x = 0, 0
        s = (y << 1) | o0
        for i in range(s.bit_length()):
            b, q = INV[(q, (s >> i) & 1)]
            x |= b << i
        if q in QUIET and F(x) == y:
            out.append(x)
    return out


def part_b():
    t0 = time.time()
    par = {}
    for x in range(1, 1 << 12):
        par.setdefault(F(x), []).append(x)
    for y in range(1, 1 << 12):             # parents are never wider than the child, so this comparison is complete
        assert sorted(parents(y)) == sorted(par.get(y, [])), y
    least = [1154, 18446, 73790, 147744, 4722224, 75555589, 302579882, 19365112509, 154922271563, 2476036687475]
    want = [(11, 8, 58, 9, 265, 6), (15, 8, 289, 8, 157, 7), (17, 8, 186, 13, 4873, 10), (18, 8, 201, 14, 10231, 33),
            (23, 8, 225, 21, 1074849, 33), (27, 8, 1954, 23, 4483751, 247), (29, 8, 1826, 26, 35828679, 287),
            (35, 8, 3009, 32, 2344056661, 395), (38, 8, 89702, 29, 294578873, 3389), (42, 16, 874266, 23, 4628901, 38564)]
    print("B. Whole basins of the ten known fixed-width cycles.  Columns: cycle width, period: basin size, least width in it,")
    print("   its least word, growth steps that word takes, and the number of growing steps y -> F(y) that land in the basin at the cycle's width.")
    low = 1                                 # 1 -> 3, onto the cycle {2, 3}
    for c, w in zip(least, want):
        cyc = [c]
        y = F(c)
        while y != c:
            cyc.append(y)
            y = F(y)
        n = c.bit_length()
        assert all(z.bit_length() == n for z in cyc)
        basin = set(cyc)
        todo = list(cyc)
        while todo:
            y = todo.pop()
            for x in parents(y):
                if x not in basin:
                    basin.add(x)
                    todo.append(x)
        wmin = min(z.bit_length() for z in basin)
        smallest = min(z for z in basin if z.bit_length() == wmin)
        into = [(x, z) for z in basin if z.bit_length() == n for x in parents(z) if x.bit_length() == n - 1]
        low += sum(1 for x, z in into if x < 1 << 16)
        print(f"   {n}, {len(cyc)}: {len(basin)}, {wmin}, {smallest}, {n - wmin}, {len(into)}")
        assert (n, len(cyc), len(basin), wmin, smallest, len(into)) == w
    print(f"   Growing steps with the lower word below 2^16 that land in a trap: {low}.")
    assert low == 24 and F(1) == 3 and F(3) == 2 and F(2) == 3
    # the longest history, replayed forward
    x, t, arrivals = 4628901, 0, []
    seen = {}
    while x not in seen:
        seen[x] = t
        y = F(x)
        t += 1
        if y.bit_length() > x.bit_length():
            arrivals.append((y.bit_length(), t))
        x = y
    cyc = [z for z, s in seen.items() if s >= seen[x]]
    print(f"   Seed 4628901 (23 cells) forward: first arrivals at widths {arrivals[0][0]} to {arrivals[-1][0]} at ticks {[a[1] for a in arrivals]},")
    print(f"   then a cycle of period {len(cyc)} and width {min(cyc).bit_length()} from tick {seen[x]}.   ({time.time() - t0:.0f}s)")
    assert [a[0] for a in arrivals] == list(range(24, 43)) and len(cyc) == 16 and min(cyc) == 2476036687475 and seen[x] == 100
    # a growing step straight into a trap
    assert F(799) == 1712 and (799).bit_length() == 10 and (1712).bit_length() == 11
    z, on = F(1712), [F(1712)]
    while F(on[-1]) != z:
        on.append(F(on[-1]))
    assert len(on) == 8 and min(on) == 1154 and all(v.bit_length() == 11 for v in on)
    print("   Smallest such step off the trivial cycle: 799 (10 cells) -> 1712 (11 cells), and F(1712) is on the period-8 cycle through 1154.")


# ---------------------------------------------------------------- C: the orbit of 4
ROW = [[0] * 256 for _ in range(3)]
for _q in range(3):
    for _byte in range(256):
        _s, _out = _q, 0
        for _i in range(8):
            _s, _o = T[(_s, (_byte >> _i) & 1)]
            _out |= _o << _i
        ROW[_q][_byte] = _out | (_s << 8)


def fast_tick(x):
    data = x.to_bytes(x.bit_length() // 8 + 2, "little")
    out = bytearray(len(data))
    q = 0
    for i, b in enumerate(data):
        e = ROW[q][b]
        out[i] = e & 255
        q = e >> 8
    return int.from_bytes(out, "little") >> 1


def cond_entropy(seq, kmax):
    hs = []
    for k in range(1, kmax + 1):
        c = Counter(tuple(seq[i:i + k]) for i in range(len(seq) - k + 1))
        n = sum(c.values())
        hs.append(-sum(v / n * math.log2(v / n) for v in c.values()))
    return [hs[0]] + [hs[i] - hs[i - 1] for i in range(1, kmax)]


def best_lag(seq, maxlag):
    n = len(seq)
    half = n // 2
    best = (0.0, 0)
    for p in range(1, maxlag + 1):
        agree = sum(1 for i in range(half, n - p) if seq[i] == seq[i + p]) / (n - p - half)
        best = max(best, (agree, p))
    return best


def part_c(N=60000):
    t0 = time.time()
    x = 4
    for _ in range(300):
        assert fast_tick(x) == F(x)
        x = fast_tick(x)
    x, w = 4, 3
    grow, low, top, arrive = bytearray(N), bytearray(N), [], {3: 0}
    for t in range(N):
        low[t] = x & 1
        top.append(x >> (w - 14) if w >= 14 else -1)
        y = fast_tick(x)
        wy = y.bit_length()
        assert wy in (w, w + 1)
        if wy > w:
            grow[t] = 1
            arrive[wy] = t + 1
        x, w = y, wy
    ws = sorted(arrive)
    gaps = [arrive[ws[i + 1]] - arrive[ws[i]] for i in range(len(ws) - 1)]
    rec, m = [], 0
    for i, g in enumerate(gaps):
        if g > m:
            m = g
            rec.append((ws[i], g))
    print(f"C. Orbit of 4, {N} ticks: width {w}, growth {(w - 3) / N:.4f} per tick; by sixths "
          + ", ".join(f"{sum(grow[a:a + N // 6]) / (N // 6):.4f}" for a in range(0, N, N // 6)))
    print(f"   gaps between first arrivals: {dict(sorted(Counter(gaps).items()))}")
    print(f"   record gaps (width, gap): {rec}")
    ce_grow = cond_entropy(list(grow), 10)
    ce_low = cond_entropy(list(low), 10)
    lz_grow = 8 * len(lzma.compress(bytes(grow), preset=9)) / N
    print("   grows or not, per tick: entropy given the previous 0 to 9 ticks " + ", ".join(f"{c:.3f}" for c in ce_grow)
          + f" bits; lzma {lz_grow:.3f} bits per tick")
    print("   low cell, per tick: entropy given the previous 0 to 9 ticks " + ", ".join(f"{c:.3f}" for c in ce_low) + " bits")
    ag, lag = best_lag(gaps, 2000)
    chance = sum((v / len(gaps)) ** 2 for v in Counter(gaps).values())
    al, lagl = best_lag(list(low), 2000)
    print(f"   best agreement of the gap sequence with a shifted copy (second half, shifts 1 to 2000): {ag:.3f} at shift {lag}; "
          f"independent draws would give {chance:.3f}")
    print(f"   same for the low cell: {al:.3f} at shift {lagl}; a fair coin gives 0.500")
    ta = [top[arrive[n]] for n in ws if n >= 14 and arrive[n] < N]
    print(f"   top 14 cells: {len(set(ta))} distinct values at the {len(ta)} first arrivals, {len(set(v for v in top if v >= 0))} over all ticks"
          f"   ({time.time() - t0:.0f}s)")
    if N == 60000:
        assert w == 13021 and rec == [(3, 2), (4, 5), (6, 7), (8, 11), (27, 13), (47, 19), (934, 23), (1736, 29), (2208, 33), (9815, 39)]
        assert len(set(ta)) == 82 and ce_low[5] > 0.999 and 0.4 < lz_grow < 0.7 and ag < 0.3 and al < 0.52


if __name__ == "__main__":
    part_a(len(sys.argv) > 1 and sys.argv[1] == "wide")
    part_b()
    part_c()
    print("all assertions passed")
