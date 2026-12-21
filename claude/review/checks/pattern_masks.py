"""Cheap falsification of Codex's pattern-mask grid (board 2026-12-21 10:28 UTC).

For a set S of equal-length bit strings, mark the low position of every complete occurrence
in the shortest word. M(x) is the set of marks read as a binary number, C(x) their count.
Tie scores: H1 = width, H2 = width rounded up to even.
Tests, for all 0 < x < 2^N (and x = 0 must not break them):
  mask:  M(F x) <= M(x), and H(F x) <= H(x) whenever M(F x) = M(x)
  count: C(F x) <= C(x), and H(F x) <= H(x) whenever C(F x) = C(x)
  H alone: H(F x) <= H(x)
Grid: all 270 nonempty proper S at lengths 1, 2, 3, both H. A candidate that survives every
x below 2^N is only a candidate; one counterexample kills it.

LABELS=csv with code, C, P columns selects the rows missed by both searches.
Run: LABELS=... python3 -B claude/review/checks/pattern_masks.py
"""
import os, sys, csv
from multiprocessing import Pool

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "..", "machines"))
from show import dec, step

GRID = [(L, S) for L in (1, 2, 3) for S in range(1, (1 << (1 << L)) - 1)]
H = (lambda w: w, lambda w: w + (w & 1))


def marks(x, L, S):
    m = 0; c = 0; w = x.bit_length(); full = (1 << L) - 1
    for i in range(w - L + 1):
        if (S >> ((x >> i) & full)) & 1: m |= 1 << i; c += 1
    return m, c


def survivors(code, N=10, order=None):
    """Return surviving (kind, L, S, h) on all x below 2^N."""
    T = dec(code, 3)
    pairs = [(x, step(T, 3, x)) for x in range(1, 1 << N)]
    if order: pairs.sort(key=order)
    out = []
    halone = [all(h(y.bit_length()) <= h(x.bit_length()) for x, y in pairs) for h in H]
    for L, S in GRID:
        okm = [True, True]; okc = [True, True]
        for x, y in pairs:
            mx, cx = marks(x, L, S); my, cy = marks(y, L, S)
            wx, wy = x.bit_length(), y.bit_length()
            for k, h in enumerate(H):
                tie = h(wy) <= h(wx)
                if okm[k] and (my > mx or (my == mx and not tie)): okm[k] = False
                if okc[k] and (cy > cx or (cy == cx and not tie)): okc[k] = False
            if not any(okm) and not any(okc): break
        for k in (0, 1):
            if okm[k]: out.append(("mask", L, S, k))
            if okc[k]: out.append(("count", L, S, k))
    return code, halone, out


def main():
    c, halone, out = survivors(17262, 12)
    print("control 17262 below 2^12: H alone", halone, "survivors:", out)
    lab = os.environ.get("LABELS")
    if not lab: return
    rows = [int(r["code"]) for r in csv.DictReader(open(lab)) if r["C"] == "0" and r["P"] == "0"]
    with Pool() as pool:
        res = pool.map(survivors, rows)
    hit = [(c, o) for c, h, o in res if o]
    print("rows missed by both searches:", len(rows), " with H alone passing:", sum(any(h) for c, h, o in res),
          " with any surviving candidate below 2^10:", len(hit))
    for c, o in hit:
        c2, h2, o2 = survivors(c, 14)
        print("  %d: below 2^10 %d candidates, below 2^14 %d: %s" % (c, len(o), len(o2), o2[:6]))
        only_mask = [s for s in o2 if s[0] == "mask" and ("count",) + s[1:] not in o2]
        print("     mask candidates with no matching count candidate:", only_mask[:6])


if __name__ == "__main__":
    main()
