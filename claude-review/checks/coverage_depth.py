"""How deep do small concrete families of rank comparisons cover forward pairs?

A forward pair (x, y = T^d x) with y != x is COVERED by a family if some rank
in it is strictly smaller at y than at x.  Seeds are all x in [2, N] whose
first d iterates stay above 1.  Families:

  PL        popcount and binary length (two ranks).
  C(r)      Codex's colour cover for horizon r: for each affine branch
            2^j T^j = 3^s x + c with j <= r, the value
            v2(|(3^s - 2^j) x + c|) mod (r + 1), each with two opposite orders.
            Covered here means the colour vectors differ.
  C(r)+PL   both.

Output: fraction of pairs MISSED at each depth, and the first depth with a
miss.  Imports nothing from the repository; needs NumPy.
"""
import sys
from itertools import product
import numpy as np

def branches(r):
    out = set()
    for j in range(1, r + 1):
        for word in product((0, 1), repeat=j):
            s = c = 0
            for i, b in enumerate(word):
                if b:
                    c = 3 * c + 2 ** i
                    s += 1
            out.add((3 ** s - 2 ** j, c))
    return sorted(out)

def colours(x, br, r):
    cols = np.empty((len(br), len(x)), dtype=np.uint8)
    for k, (A, c) in enumerate(br):
        L = np.abs(A * x + c)
        low = L & -L
        v = np.zeros(len(x), dtype=np.int64)
        nz = low > 0
        v[nz] = np.round(np.log2(low[nz].astype(np.float64))).astype(np.int64)
        cols[k] = np.where(nz, v % (r + 1), 255)
    return cols

def popcount(a):
    c = np.zeros(len(a), dtype=np.int64)
    b = a.copy()
    while b.any():
        c += b & 1
        b >>= 1
    return c

def length(a):
    c = np.zeros(len(a), dtype=np.int64)
    b = a.copy()
    while b.any():
        c += b > 0
        b >>= 1
    return c

def main(logN, depth, rs):
    N = 1 << logN
    x = np.arange(2, N + 1, dtype=np.int64)
    px, lx = popcount(x), length(x)
    brs = {r: branches(r) for r in rs}
    cx = {r: colours(x, brs[r], r) for r in rs}
    names = ["PL"] + ["C(%d)" % r for r in rs] + ["C(%d)+PL" % rs[-2]]
    print("seeds 2..2^%d; colour coordinates: %s" % (logN, {r: len(brs[r]) for r in rs}))
    print("depth  pairs      " + "  ".join("%-9s" % n for n in names))
    y, alive = x.copy(), np.ones(len(x), dtype=bool)
    first = {}
    for d in range(1, depth + 1):
        y = np.where(y & 1 == 1, (3 * y + 1) >> 1, y >> 1)
        alive &= y > 1
        ok = alive & (y != x)
        yy = y[ok]
        pl = (popcount(yy) >= px[ok]) & (length(yy) >= lx[ok])     # missed by PL
        row, keep = [pl.mean()], None
        for r in rs:
            same = (colours(yy, brs[r], r) == cx[r][:, ok]).all(axis=0)
            row.append(same.mean())
            if r == rs[-2]:
                keep = same
        row.append((keep & pl).mean())
        for n, v in zip(names, row):
            if v > 0 and n not in first:
                first[n] = d
        print("%5d  %9d  " % (d, ok.sum()) + "  ".join("%-9.6f" % v for v in row))
        sys.stdout.flush()
    print("first depth with a missed pair:", first)

if __name__ == "__main__" and len(sys.argv) == 1:
    main(21, 20, (1, 2, 3, 4, 5))


def width_family(logN, depth, moduli):
    """Codex's width-residue cover (16:27): two ranks per modulus m, by width
    mod m in either orientation, each united with numerical order inside one
    width.  A distinct pair is missed exactly when the width difference is a
    nonzero multiple of m.  W(m1,m2,..) uses several moduli at once."""
    N = 1 << logN
    x = np.arange(2, N + 1, dtype=np.int64)
    lx = length(x)
    y, alive = x.copy(), np.ones(len(x), dtype=bool)
    print("width-residue families, seeds 2..2^%d" % logN)
    print("depth  " + "  ".join("%-12s" % ("W" + str(m)) for m in moduli))
    for d in range(1, depth + 1):
        y = np.where(y & 1 == 1, (3 * y + 1) >> 1, y >> 1)
        alive &= y > 1
        ok = alive & (y != x)
        diff = length(y[ok]) - lx[ok]
        row = []
        for m in moduli:
            ms = m if isinstance(m, tuple) else (m,)
            miss = diff != 0
            for mm in ms:
                miss &= diff % mm == 0
            row.append(miss.mean())
        if d in (1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 30, 40, 60):
            print("%5d  " % d + "  ".join("%-12.3e" % v for v in row))

if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "width":
    width_family(21, 60, (2, 3, 5, 8, (2, 3), (2, 3, 4, 5)))
