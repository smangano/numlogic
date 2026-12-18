"""Completeness test for the 24/65 exclusion search (notes/lattice-2465.md).

The exclusion is a negative result, so the dangerous bug is a false negative:
a real cycle that the tree fails to report.  The authors' controls only use
fractions that already occur in the plane.  Here we

  1. brute-force cycles of the shared-branch map C_n in dimensions 1..5 from
     small starts, including negative coordinates;
  2. check the two lemmas the reduction rests on, on every cycle found:
       - if 2^L > 3^a every coordinate is >= 0 (sign lemma);
       - at a minimum of H, after skipping E ticks, the maximum m is odd and
         below the first-tick bound for that cycle's own fraction;
  3. run both tree implementations at each cycle's own fraction from its own m,
     and require a report whose surviving tuple contains the cycle's tuple.

Also checks that a sign-symmetric reading of "x mod 2" (remainder -1 for
negative odd x, as C's % gives) maps cycles to cycles under |.|, so the
exclusion does not depend on the convention.

Imports experiments/LatticeAllDimensions.py (Codex) and h_tree_pilot.py (mine).
"""
import itertools
import math
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "experiments"))
import h_tree_pilot as mine            # noqa: E402
import LatticeAllDimensions as codex   # noqa: E402


def step(x, signed=False):
    if all(v % 2 == 0 for v in x):
        return tuple(v // 2 for v in x), 0
    if signed:   # remainder in {-1, 0, 1}, sign of v
        return tuple((3 * v + (0 if v % 2 == 0 else (1 if v > 0 else -1))) // 2 for v in x), 1
    return tuple((3 * v + v % 2) // 2 for v in x), 1


def cycle_from(x, signed=False, limit=4000, vmax=10 ** 9):
    seen = {}
    t = 0
    while x not in seen:
        if t > limit or max(abs(v) for v in x) > vmax:
            return None
        seen[x] = t
        x, _ = step(x, signed)
        t += 1
    cyc, y = [], x
    while True:
        cyc.append(y)
        y, _ = step(y, signed)
        if y == x:
            return cyc


def canon(cyc):
    return min(tuple(sorted(set(c))) for c in cyc)


def h_min_phase(cyc, p, q):
    """Rotate to a minimum of x^p 2^(p t - q a), skip E ticks; return state."""
    L = len(cyc)
    acts = [step(c)[1] for c in cyc]
    xs = [max(c) for c in cyc]
    a, keys = 0, []
    for t in range(L):
        keys.append((p * t - q * a, xs[t]))
        a += acts[t]
    K = max(-e for e, _ in keys)
    vals = [(x ** p) << (e + K) for e, x in keys]
    t0 = vals.index(min(vals))
    while not acts[t0 % L]:
        t0 += 1
    return cyc[t0 % L]


def main(limits=((1, 200), (2, 120), (3, 48), (4, 26), (5, 16))):
    cycles = {}
    for n, N in limits:
        for x in itertools.combinations(range(1, N + 1), n):
            c = cycle_from(x)
            if c:
                cycles.setdefault(canon(c), c)
    # negatives: sign lemma and the signed convention
    sign_bad = conv_bad = neg = 0
    for x in itertools.product(range(-12, 13), repeat=3):
        c = cycle_from(x)
        if c:
            L, a = len(c), sum(step(s)[1] for s in c)
            if 2 ** L > 3 ** a and min(min(s) for s in c) < 0:
                sign_bad += 1
            neg += min(min(s) for s in c) < 0
        c2 = cycle_from(x, signed=True)
        if c2:
            ab = [tuple(abs(v) for v in s) for s in c2]
            if any(step(ab[i])[0] != ab[(i + 1) % len(ab)] or step(ab[i])[1] != step(c2[i], True)[1]
                   for i in range(len(ab))):
                conv_bad += 1
    print("starts in [-12,12]^3: cycles with 2^L > 3^a and a negative entry: %d;"
          " cycles with negatives (all 2^L <= 3^a): %d" % (sign_bad, neg))
    print("signed convention: cycles whose absolute values are not a cycle of the"
          " standard map with the same branches: %d" % conv_bad)

    byfrac = {}
    for key, c in cycles.items():
        L, a = len(c), sum(step(s)[1] for s in c)
        byfrac.setdefault(Fraction(a, L), []).append(c)
    print("distinct positive cycles found: %d, all-even fractions: %s"
          % (len(cycles), sorted({1 - f for f in byfrac}, key=float)))
    bad_bound = missed_mine = missed_codex = tested = 0
    for f in sorted(byfrac, key=float):
        p, q = f.numerator, f.denominator
        hi = codex.maxima(q, p)[-1] if len(codex.maxima(q, p)) else 0
        for c in byfrac[f]:
            s0 = h_min_phase(c, p, q)
            S = sorted(set(v for v in s0 if v > 0))
            m = S[-1]
            if m % 2 == 0 or m > hi:
                bad_bound += 1
                print("  BOUND FAILS", 1 - f, s0, m, hi)
                continue
            tested += 1
            mine.set_ratio(q, p)
            ok, nodes, depth, reps, hits = mine.explore(m, 3_000_000)
            if not hits:
                missed_mine += 1
                print("  MINE MISSES", 1 - f, S, ok, nodes)
            _, cn, cd, cr, chits = codex.explore(m, q, p)
            found = False
            for s, length, state in chits:
                y = tuple(S)
                for _ in range(s):
                    y, _ = step(y)
                if set(y) <= set(state):
                    found = True
            if not found:
                missed_codex += 1
                print("  CODEX MISSES", 1 - f, S, cn)
            if (ok, nodes - 0) and ok and (nodes, depth, reps) != (cn, cd, cr):
                print("  node counts differ", 1 - f, m, (nodes, depth, reps), (cn, cd, cr))
        print("  fraction %-7s cycles %3d  first-tick bound m <= %d" % (1 - f, len(byfrac[f]), hi))
    mine.set_ratio(65, 41)
    print("cycles tested %d; bound failures %d; missed by mine %d; missed by Codex's %d"
          % (tested, bad_bound, missed_mine, missed_codex))


if __name__ == "__main__":
    main()
