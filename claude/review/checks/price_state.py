"""One-tick scores "bit prices plus a charge on the scanner's final state" (board 2026-12-21 05:58 to 06:18 UTC).

1. 25902 with prices (4, 1) and state charges (0, 2, 0): strict drop off the fixed points.
2. 40590: Codex's A/B identities, the two-tick drop of width + 3*zeros, and LP
   infeasibility of every one-tick price-plus-state score.
3. With LABELS=path (csv with code, C, P): an LP per row asking for prices p0, p1 >= 1
   and three real state charges with score(F x) <= score(x) for all 0 < x < 2^10.
   Feasible rows are rechecked below 2^14.

Needs scipy for parts 2 and 3. Run: python3 -B claude/review/checks/price_state.py
"""
import os, sys, csv

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "..", "machines"))
from show import dec, step


def feats(T, x):
    """(zeros, ones, final state before padding) of the shortest encoding."""
    q = 0; z = 0; o = 0
    while x:
        b = x & 1; q = T[q, b][0]; z += 1 - b; o += b; x >>= 1
    return z, o, q


def score(T, x, p, c):
    z, o, q = feats(T, x)
    return p[0] * z + p[1] * o + c[q]


def lp(T, N=10):
    from scipy.optimize import linprog
    rows = set()
    for x in range(1, 1 << N):
        y = step(T, 3, x)
        if y == x: continue
        a = feats(T, x); b = feats(T, y)
        r = [b[0] - a[0], b[1] - a[1], 0, 0, 0]
        r[2 + b[2]] += 1; r[2 + a[2]] -= 1
        rows.add(tuple(r))
    rows = sorted(rows)
    res = linprog([1, 1, 0, 0, 0], A_ub=rows, b_ub=[0] * len(rows),
                  bounds=[(1, 50), (1, 50)] + [(-200, 200)] * 3, method="highs")
    if res.status not in (0, 2): raise RuntimeError(res.message)
    return res.x if res.status == 0 else None


def main():
    T = dec(25902, 3)
    bad = 0; fixed = 0
    for x in range(1, 1 << 20):
        y = step(T, 3, x)
        if y == x: fixed += 1; continue
        if score(T, y, (4, 1), (0, 2, 0)) >= score(T, x, (4, 1), (0, 2, 0)): bad += 1
    print("25902, prices (4,1), charges (0,2,0): non-strict steps below 2^20:", bad, " fixed points:", fixed)
    W = lambda m, d, p: int("1" * m + "0" * d + "1" * p, 2)
    assert all(step(T, 3, W(m, d, 0)) == W(m + 2, d - 1, 0) for m in range(1, 60, 2) for d in range(1, 40))
    print("25902: 1^m 0^d -> 1^(m+2) 0^(d-1) for odd m < 60, d < 40")

    T = dec(40590, 3)
    for m in range(1, 40, 2):
        for p in range(2, 30, 2):
            for d in range(2, 30):
                assert step(T, 3, W(m, d, p)) == W(m + 2, d, p - 1)
                assert step(T, 3, W(m, d, p - 1)) == W(m + 2, d - 2, p)
                assert feats(T, W(m, d, p))[2] == 1 == feats(T, W(m, d, p - 1))[2]
    g = lambda x: x.bit_length() + 3 * (x.bit_length() - bin(x).count("1"))
    bad = sum(1 for x in range(1, 1 << 18) if (x & (x + 1)) and g(step(T, 3, step(T, 3, x))) >= g(x))
    print("40590: A/B identities hold on 5,880 triples; two-tick non-drops of width + 3*zeros with a zero present, below 2^18:", bad)
    print("40590 one-tick price-plus-state LP:", "feasible" if lp(T) is not None else "infeasible")

    lab = os.environ.get("LABELS")
    if lab:
        ok = []
        rows = list(csv.DictReader(open(lab)))
        for r in rows:
            T = dec(int(r["code"]), 3)
            s = lp(T)
            if s is None: continue
            p = (s[0], s[1]); c = tuple(s[2:])
            good = all(score(T, step(T, 3, x), p, c) <= score(T, x, p, c) + 1e-7 for x in range(1, 1 << 14))
            ok.append((int(r["code"]), r["C"] + r["P"], good))
        print("development rows:", len(rows), " LP-feasible:", len(ok), " of which hold below 2^14:", sum(g for *_, g in ok))
        print("  ", ok)
        print("   feasible among rows missed by both searches:", sum(1 for _, l, g in ok if l == "00" and g))


if __name__ == "__main__":
    main()
