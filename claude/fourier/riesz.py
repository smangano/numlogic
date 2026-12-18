"""Riesz product for aligned-pair survivors.

Seeds surviving n pairs are the residues r(e) = -sum_j e_j 8^j 9^{-(j+1)} mod 8^n,
e in {0,1}^n.  S_n(h) = sum_e exp(2 pi i h r(e)/8^n) = prod_j (1 + exp(2 pi i h a_j/8^n)).
Run: python3 riesz.py
"""
import numpy as np, math, sys

def residues(n):
    M = 8**n
    a = [(-pow(8, j) * pow(9, -(j+1), M)) % M for j in range(n)]
    r = np.zeros(1, dtype=np.uint64)
    for aj in a:                       # subset sums mod 2^(3n), 3n <= 63
        r = np.concatenate([r, (r + np.uint64(aj)) & np.uint64(M-1)])
    return a, r

def check_bruteforce(n):
    a, r = residues(n)
    M = 8**n
    surv = []
    for w in range(M):
        x = w; ok = True
        for _ in range(n):
            if x % 8 == 0: x = 9*x//8
            elif x % 8 == 7: x = (9*x+1)//8
            else: ok = False; break
        if ok: surv.append(w)
    assert sorted(int(v) for v in r) == surv, n
    return len(surv)

def absS(n, H):
    """|S_n(h)| for h = 0..H-1 (exact phases via 64-bit wraparound)."""
    a, _ = residues(n)
    M = 8**n
    h = np.arange(H, dtype=np.uint64)
    logs = np.zeros(H)
    out = np.ones(H)
    for aj in a:
        ph = ((h * np.uint64(aj)) & np.uint64(M-1)).astype(np.float64) / M
        out *= 2*np.abs(np.cos(np.pi*ph))
    return out

if __name__ == "__main__":
    for n in (3, 4, 5):
        print("brute-force check n=%d: %d survivors = 2^n" % (n, check_bruteforce(n)))
    n = 21
    a, r = residues(n)
    r.sort()
    print("\nTrue counts N(8^m, n=%d) = #{survivors of n pairs below 8^m} vs heuristic 2^n 8^(m-n), trivial 2^m" % n)
    for m in range(n, 11, -1):
        cnt = int(np.searchsorted(r, np.uint64(8**m)))
        print("  m=%2d k=%2d  true=%8d  heuristic=%12.3f  trivial=%d" % (m, n-m, cnt, 2**n*8.0**(m-n), 2**m))
    # uniformity of r/8^n in 4096 bins
    bins = (r >> np.uint64(3*n-12)).astype(np.int64)
    c = np.bincount(bins, minlength=4096)
    exp = 2**n/4096
    print("  chi^2/dof over 4096 top-digit bins: %.3f (1 = Poisson-like)" % (((c-exp)**2/exp).sum()/4095))
    print("\nLow-frequency sums L1(k) = sum_{|h|<8^k} |S_n(h)|, n=%d" % n)
    print("  Fourier bound on N(8^m,n) is about 2*8^-k*L1(k); it beats the trivial 2^(n-k) iff L1 < 2^n 4^k / 2")
    for k in range(1, 8):
        H = 8**k
        s = absS(n, H)
        L1 = s[0] + 2*s[1:].sum()
        nz = s[1:]
        print("  k=%d  L1=%.4g  L1/2^n=%.4g  L1/(8^k (4/pi)^n)=%.4g  max_{h!=0}|S|/2^n=%.4g  mean log|S|=%.3f  -> bound %.4g vs trivial %d vs true %d"
              % (k, L1, L1/2**n, L1/(H*(4/math.pi)**n), nz.max()/2**n, np.log(np.maximum(nz,1e-300)).mean(),
                 2*L1/H, 2**(n-k), int(np.searchsorted(r, np.uint64(8**(n-k))))))
    print("\nFull L1 norm, exact for small n, against (2/sin(pi/16))^n = %.5f^n" % (2/math.sin(math.pi/16)))
    for n2 in (4, 5, 6, 7):
        s = absS(n2, 8**n2)
        print("  n=%d  ||S||_1^(1/n)=%.5f   8*4/pi=%.5f" % (n2, s.sum()**(1/n2), 32/math.pi))
