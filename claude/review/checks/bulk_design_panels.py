"""Stage 0 check of Codex's bulk-count design (notes/bulk-descent-research-design.md,
board 2026-12-19 09:43).

1. Confirms the address formula x = -(sum_i R^i a_i B_i) mod 2^t, a_i = 3^{-H_i},
   on random seeds, including the Stage 1 block length.
2. For the three Stage 1 sizes (constant profile, 2L/3 odd steps per block),
   computes the exact rank over Q of every strictly lower s-by-s panel of the
   digit matrix M_{ki} = floor(a_i / R^(k-i)) mod R and prints the first
   nonzero 3-by-3 minor.  The design's two-summary hypothesis needs rank <= 2.
3. Confirms each block of the N=96 constant profile has many passing choices,
   so every column of every panel varies.

Run: python3 -B claude/review/checks/bulk_design_panels.py   (a few seconds)
"""
from fractions import Fraction
from itertools import combinations
import random

def T(x): return (3*x+1)//2 if x & 1 else x//2

def address(word, L, t):
    # Codex's formula: x = -(sum_i R^i a_i B_i) mod 2^t, a_i = 3^{-H_i}
    R, mod = 1 << L, 1 << t
    total, H = 0, 0
    for i in range(0, len(word), L):
        blk = word[i:i+L]; B = 0
        for j, b in enumerate(blk):
            if b: B = 3*B + (1 << j)
        H += sum(blk)
        total += (R ** (i // L)) * pow(3, -H, mod) * B
    return (-total) % mod

def word_of(x, t):
    w = []
    for _ in range(t):
        w.append(x & 1); x = T(x)
    return w

# sanity: the formula inverts the parity word on random seeds
rnd = random.Random(5)
for L, t in ((3, 6), (4, 12), (12, 192)):
    for _ in range(300):
        x = rnd.randrange(1 << t)
        assert address(word_of(x, t), L, t) == x
print("address formula verified on random seeds")

def rank(rows):
    M = [[Fraction(v) for v in r] for r in rows]
    r = 0; n = len(M[0])
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]
                M[i] = [a - f*b for a, b in zip(M[i], M[r])]
        r += 1
    return r

def det3(A):
    return (A[0][0]*(A[1][1]*A[2][2]-A[1][2]*A[2][1]) - A[0][1]*(A[1][0]*A[2][2]-A[1][2]*A[2][0])
            + A[0][2]*(A[1][0]*A[2][1]-A[1][1]*A[2][0]))

for N, s, L, ones in ((96, 4, 12, 8), (300, 5, 24, 16), (864, 6, 48, 32)):
    t, m = 2*N, s*s
    R, mod = 1 << L, 1 << t
    a = [pow(3, -ones*(i+1), mod) for i in range(m)]
    M = [[(a[i] // R**(k-i)) % R if i <= k else 0 for i in range(m)] for k in range(m)]
    ranks = []
    first = None
    for gk in range(s):
        for gi in range(gk):
            panel = [M[k][gi*s:(gi+1)*s] for k in range(gk*s, (gk+1)*s)]
            ranks.append(rank(panel))
            if first is None:
                for rr in combinations(range(s), 3):
                    for cc in combinations(range(s), 3):
                        sub = [[panel[r][c] for c in cc] for r in rr]
                        d = det3(sub)
                        if d != 0:
                            first = (gk, gi, rr, cc, sub, d); break
                    if first: break
    print("N=%d (s=%d, L=%d): ranks of the %d strictly lower panels: %s" % (N, s, L, len(ranks), sorted(set(ranks))))
    gk, gi, rr, cc, sub, d = first
    print("   first nonzero 3x3 minor: row group %d, column group %d, rows %s, cols %s, entries %s, det %d"
          % (gk, gi, [gk*s+r for r in rr], [gi*s+c for c in cc], sub, d))

# Every block varies: count passing choices (distinct B) per block in the constant profile.
from math import log2
for N, s, L, ones in ((96, 4, 12, 8),):
    m = s * s
    counts = []
    for i in range(m):
        Bs = set()
        for mask in range(1 << L):
            if bin(mask).count("1") != ones:
                continue
            ok, h, B = True, 0, 0
            for j in range(L):
                bit = (mask >> j) & 1
                h += bit
                if bit:
                    B = 3 * B + (1 << j)
                if (ones * i + h) * log2(3) <= L * i + j + 1:
                    ok = False
                    break
            if ok:
                Bs.add(B)
        counts.append(len(Bs))
    print("N=%d: distinct passing block values per block, min %d, max %d" % (N, min(counts), max(counts)))
