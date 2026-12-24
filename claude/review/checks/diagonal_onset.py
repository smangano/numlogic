"""Review of PR 74: how far do the exact exclusions of a diagonal window price on 1494 and 14031 reach?

Bad-cop thread, 24 December 2026.  Run from the repository root:

    python3 -B claude/review/checks/diagonal_onset.py replay            # the two witnesses of PR 74, with my own levels
    python3 -B claude/review/checks/diagonal_onset.py grid              # floating-point screen: slope, phase, onset

The words are built here in two ways that share no code: by sweeps (the rule of SmallMachineDiagonal.lean) and
from the rows of the real ticks.  Nothing is imported from experiments/diagonal-screen or from the screen of the
coordinate-change thread.  `grid` needs SciPy and is floating point: it says where an exact witness should be
looked for and proves nothing.  `replay` is exact and needs only the standard library.

A cut of slope M puts bit k of tick t on level s = k + M*t.
  M = 2: the diagonal reading.  A cell is (state, bit), six letters.
  M = 3: the tilted reading proposed in PR 74.  A cell is (state, bit, bit emitted one position earlier), twelve
         letters; the extra bit is 0 at position 0.
A word is a level with its leading quiet cells removed.  A comparison is a word U at level s against the word V at
level s + M on the same orbit, for s at or after the last seed bit, so that V depends on U alone.

The family tested is the one of PR 74:  P(Y) = |Y| + sum of w(g) N(g, Y)  over the windows g of K cells of the
word padded with K - 1 markers on each side, with w(g) >= 0 when g has no marker and w(g) any real number
otherwise, and no cap.  A witness is a list of comparisons with positive integer multipliers such that the summed
change of N(g, .) is 0 for every window with a marker and >= 0 for every other window, while the summed change of
length is positive.  Then P(V) <= P(U) cannot hold on all of them.
"""
import csv
import os
import random
import subprocess
import sys
import time
from collections import Counter

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
QUIET = {1494: 0, 14031: 4, 13815: 4, 40374: 0}        # the cell (state, 0) that stays put and writes 0
SYM = "abcdef"


def table(code):
    return [code // 6 ** j % 6 for j in range(6)]       # entry 2*state + bit = 2*next state + output


# ---- levels by sweeps: the rule of SmallMachineDiagonal.lean -------------------------------------------------------
def sweep_levels(code, x, last):
    """Levels 0..last of the diagonal reading (M = 2), each a list of cells 2*state + bit."""
    T = table(code)
    ys, out = [x & 1], []
    out.append(list(ys))
    for s in range(last):
        b, new = (x >> (s + 1)) & 1, []
        for y in ys:
            new.append(2 * (T[y] // 2) + b)
            b = T[y] % 2
        if s % 2 == 1:
            new.append(b)                               # a new scanner in state A
        ys = new
        out.append(list(ys))
    return out


# ---- levels from the rows of the real ticks ------------------------------------------------------------------------
def row_cells(code, T, y):
    """For one row: the cells 2*state + bit and the emitted bits, position by position, and the next row."""
    q, cells, outs, raw = 0, [], [], 0
    for k in range(y.bit_length() + 3):
        cell = 2 * q + ((y >> k) & 1)
        q, o = divmod(T[cell], 2)
        cells.append(cell)
        outs.append(o)
        raw |= o << k
    assert 2 * q == QUIET[code] and T[2 * q] == 2 * q, "the scanner has not come to rest"
    return cells, outs, raw >> 1


class Orbit:
    """Rows of the orbit of x, extended on demand; transient and period once the orbit repeats."""

    def __init__(self, code, x):
        self.code, self.T, self.x = code, table(code), x
        self.vals, self.cells, self.outs = [x], [], []
        self.longest = 0

    def need(self, t):
        while len(self.cells) <= t:
            c, o, nxt = row_cells(self.code, self.T, self.vals[len(self.cells)])
            self.cells.append(c)
            self.outs.append(o)
            self.vals.append(nxt)
            self.longest = max(self.longest, len(c))

    def settle(self, cap):
        """Run until a value repeats (or cap rows).  Returns (transient, period) or None."""
        seen = {}
        for t in range(cap):
            self.need(t)
            v = self.vals[t]
            if v in seen:
                return seen[v], t - seen[v]
            seen[v] = t
        return None

    def word(self, m, s):
        """Level s of the cut of slope m, leading quiet cells removed, as bytes."""
        self.need(s // m)
        quiet = QUIET[self.code]
        out = bytearray()
        for t in range(max(0, (s - self.longest) // m), s // m + 1):
            k, c = s - m * t, self.cells[t]
            if m == 2:
                cell = c[k] if k < len(c) else quiet
                if out or cell != quiet:
                    out.append(cell)
            else:
                if k < len(c):
                    cell = 2 * c[k] + (self.outs[t][k - 1] if k else 0)
                elif k == len(c):
                    cell = 2 * quiet + self.outs[t][k - 1]
                else:
                    cell = 2 * quiet
                if out or cell != 2 * quiet:
                    out.append(cell)
        return bytes(out)


def counts(word, k):
    if not word:
        return Counter()
    padded = b"^" * (k - 1) + word + b"$" * (k - 1)
    return Counter(padded[i:i + k] for i in range(len(padded) - k + 1))


def show(word, m):
    if m == 2:
        return " ".join(SYM[c] for c in word) or "(empty)"
    return " ".join(SYM[c // 2] + str(c % 2) for c in word) or "(empty)"


# ---- checks of the code itself -------------------------------------------------------------------------------------
def self_test():
    sys.path.insert(0, os.path.join(ROOT, "claude", "machines"))
    from show import dec, step
    for code in QUIET:
        Tm = dec(code, 3)
        for x in list(range(300)) + [random.Random(code).getrandbits(60) | 1 << 59 for _ in range(5)]:
            o = Orbit(code, x)
            o.need(40)
            y = x
            for t in range(40):
                assert o.vals[t] == y, (code, x, t)
                y = step(Tm, 3, y)
            lv = sweep_levels(code, x, 60)
            for s in range(61):
                w = bytes(lv[s]).lstrip(bytes([QUIET[code]]))
                assert w == o.word(2, s), (code, x, s)
    # the example in experiments/diagonal-screen/README.md of PR 74: seed 64 on 1494
    o = Orbit(1494, 64)
    got = (show(o.word(2, 9), 2), show(o.word(2, 11), 2), show(o.word(3, 14), 3), show(o.word(3, 17), 3))
    assert got == ("b c b a", "e b a c b", "d1 a0 b0", "e1 b1 d1"), got
    # the tilted cell is the diagonal cell plus the bit of the next cell of the same diagonal level
    for code in (1494, 14031):
        for x in (64, 1000, 77777):
            o = Orbit(code, x)
            o.need(40)
            for t in range(20):
                for k in range(2, len(o.cells[t])):
                    nxt = o.cells[t + 1]
                    assert o.outs[t][k - 1] == (nxt[k - 2] % 2 if k - 2 < len(nxt) else 0)
    print("self-test: sweeps = rows of real ticks on four tables; the example of PR 74 reproduces; "
          "saved bit = bit of the next cell on the same diagonal level")


# ---- the witnesses of PR 74 ----------------------------------------------------------------------------------------
def check_witness(code, m, rows, kmax, by_sweeps=False):
    """rows: (seed, source level, multiplier).  Integers only.  Returns a summary or raises."""
    net = {k: Counter() for k in range(1, kmax + 1)}
    gain, offsets, seen = 0, [], set()
    cache = {}
    for x, s, mult in rows:
        assert mult > 0 and s >= x.bit_length() - 1, "a source before the last seed bit, or a bad multiplier"
        if by_sweeps:
            if x not in cache:
                cache.clear()
                cache[x] = sweep_levels(code, x, max(r[1] for r in rows if r[0] == x) + m)
            q = bytes([QUIET[code]])
            u, v = bytes(cache[x][s]).lstrip(q), bytes(cache[x][s + m]).lstrip(q)
        else:
            if x not in cache:
                cache.clear()
                cache[x] = Orbit(code, x)
            u, v = cache[x].word(m, s), cache[x].word(m, s + m)
        assert u and (s % m, u) not in seen, "an empty or repeated source word"
        seen.add((s % m, u))
        offsets.append(s - x.bit_length())
        gain += mult * (len(v) - len(u))
        for k, total in net.items():
            d = counts(v, k)
            d.subtract(counts(u, k))
            for g, ch in d.items():
                total[g] += mult * ch
    assert gain > 0, "no gain in length"
    for k, total in net.items():
        for g, ch in total.items():
            assert ch >= 0 and not (ch and (b"^" in g or b"$" in g)), ("unbalanced window", k, g, ch)
    return dict(rows=len(rows), seeds=len({r[0] for r in rows}), gain=gain, offsets=offsets,
                phases=sorted({r[1] % m for r in rows}))


def read_rows(text):
    it = csv.reader(text.strip().splitlines())
    head = next(it)
    assert head[:3] == ["seed", "level", "multiplicity"], head
    return [tuple(int(v) for v in row[:3]) for row in it]


def replay(rev="4c9c3d1"):
    self_test()
    for code in (1494, 14031):
        text = subprocess.check_output(["git", "show", f"{rev}:experiments/diagonal-screen/{code}.csv"], cwd=ROOT, text=True)
        rows = read_rows(text)
        t0 = time.time()
        a = check_witness(code, 2, rows, 6, by_sweeps=True)
        b = check_witness(code, 2, rows, 6)
        assert a["gain"] == b["gain"]
        off = Counter(a["offsets"])
        early = sum(v for d, v in off.items() if d <= 2)
        print(f"{code}: witness of {rev} holds with my levels, by sweeps and by rows: {a['rows']} comparisons, {a['seeds']} seeds, "
              f"K = 1..6, source levels of parity {a['phases']}, {time.time() - t0:.0f} s")
        print(f"   source level minus seed width: smallest {min(off)}, largest {max(off)}; {early} comparisons at width + 1 or + 2, "
              f"{sum(v for d, v in off.items() if d <= 4)} up to + 4, {sum(v for d, v in off.items() if d <= 20)} up to + 20, "
              f"{sum(v for d, v in off.items() if d > 100)} beyond + 100")
        mult = sum(r[2] for r in rows)
        w_early = sum(r[2] for r in rows if r[1] - r[0].bit_length() <= 2)
        print(f"   share of the total multiplier carried by comparisons at width + 1 or + 2: {w_early / mult:.3f}")


# ---- a sample of comparisons, and the search for a witness ---------------------------------------------------------
def seeds_for(code):
    rng = random.Random(5)
    long = []
    for _ in range(80):
        n = rng.randint(20, 100)
        long.append(rng.getrandbits(n) | 1 << (n - 1))
    return list(range(1, 1 << 11)) + long


def sample(code, m, cap=1300):
    """{(phase, U): [V, largest (level - width) seen, a (seed, level) with that offset]} over whole transients."""
    out = {}
    for x in seeds_for(code):
        o = Orbit(code, x)
        tp = o.settle(cap)
        n = x.bit_length()
        rows = (tp[0] + tp[1]) if tp else cap - 60
        o.need(rows + 60)
        last = m * rows + o.longest + m             # the words repeat from here on
        prev = {}
        for s in range(max(n - 1, 0), last + m + 1):
            w = o.word(m, s)
            if s - m in prev and prev[s - m]:
                key = ((s - m) % m, prev[s - m])
                off = s - m - n
                if key not in out:
                    out[key] = [w, off, (x, s - m)]
                else:
                    assert out[key][0] == w, "the same word has two successors"
                    if off > out[key][1]:
                        out[key][1], out[key][2] = off, (x, s - m)
            prev[s] = w
            prev.pop(s - 2 * m, None)
    return out


def system(smp, phase, k, onset):
    keys = [key for key, v in smp.items() if key[0] == phase and v[1] >= onset]
    feat, rows, cols, vals, dlen = {}, [], [], [], []
    for i, key in enumerate(keys):
        v = smp[key][0]
        d = counts(v, k)
        d.subtract(counts(key[1], k))
        dlen.append(len(v) - len(key[1]))
        for g, ch in d.items():
            if ch:
                rows.append(i)
                cols.append(feat.setdefault(g, len(feat)))
                vals.append(ch)
    return keys, feat, rows, cols, vals, dlen


def solve(smp, phase, k, onset):
    """Floating point.  Returns (verdict, keys, multipliers, system)."""
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix, csr_matrix, vstack
    S = system(smp, phase, k, onset)
    keys, feat, rows, cols, vals, dlen = S
    if not keys or max(dlen) <= 0:
        return "no growing comparison", keys, None, S
    A = coo_matrix((vals, (cols, rows)), shape=(len(feat), len(keys))).tocsr()      # feature by comparison
    names = sorted(feat, key=feat.get)
    bd = np.array([b"^" in g or b"$" in g for g in names])
    res = linprog(np.ones(len(keys)), A_ub=-A[~bd], b_ub=np.zeros(int((~bd).sum())),
                  A_eq=vstack([A[bd], csr_matrix(np.array(dlen, float)[None, :])]).tocsr(),
                  b_eq=np.r_[np.zeros(int(bd.sum())), 1.0], bounds=(0, None), method="highs",
                  options={"time_limit": 150})
    verdict = {0: "witness", 2: "no witness: a price fits the sample"}.get(res.status, f"inconclusive (status {res.status})")
    return verdict, keys, (res.x if res.status == 0 else None), S


def grid():
    self_test()
    plan = [(1494, 2, 6), (14031, 2, 6), (40374, 2, 5), (13815, 2, 5), (1494, 3, 4), (14031, 3, 4)]
    # slope 3 with windows of five cells did not finish in ten minutes here; four cells take seconds
    for code, m, k in plan[int(sys.argv[2]) if len(sys.argv) > 2 else 0:]:
        t0 = time.time()
        smp = sample(code, m)
        print(f"{code}, slope {m}, windows of {k} cells: {len(smp)} distinct comparisons ({time.time() - t0:.0f} s)", flush=True)
        for phase in range(m):
            line = []
            for onset in ((1, 3, 5, 21, 101, 301) if m == 2 else (1, 21, 101)):
                t0 = time.time()
                verdict, keys, x, S = solve(smp, phase, k, onset)
                grow = sum(d > 0 for d in S[5])
                line.append(f"from width + {onset}: {verdict} ({len(keys)} comparisons, {grow} growing, {len(S[1])} windows, {time.time() - t0:.0f} s)")
            print(f"   levels = {phase} mod {m}:\n      " + "\n      ".join(line), flush=True)


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "replay"
    if mode == "replay":
        replay(*sys.argv[2:3])
    elif mode == "grid":
        grid()
    else:
        raise SystemExit("modes: replay, grid [first plan entry]")
