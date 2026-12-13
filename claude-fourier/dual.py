"""3-adic dual form of the Riesz product at low frequencies, and the decoupling gap.
Run: python3 dual.py   (imports riesz.py from the same folder)
"""
import numpy as np, math
from riesz import residues

def factors(n, H):
    a, _ = residues(n); M = 8**n
    h = np.arange(H, dtype=np.uint64)
    return [2*np.abs(np.cos(np.pi*((h*np.uint64(aj)) & np.uint64(M-1)).astype(np.float64)/M)) for aj in a]

def dual_factors(n, H):
    out = []
    for j in range(n):
        q = 9**(j+1); u = pow(8, -(n-j), q)
        ph = np.array([(-(h % q)*u) % q for h in range(H)], dtype=object)
        out.append(2*np.abs(np.cos(np.pi*np.array([float(p)/q for p in ph]))))
    return out

n = 21
for k in (2, 3, 4):
    H = 8**k
    F = factors(n, H); D = dual_factors(n, H)
    err = max(float(np.max(np.abs(f-d))) for f, d in zip(F, D))
    print("k=%d: max |2-adic factor - 3-adic factor| over all levels and h<8^k = %.3g" % (k, err))
print()
print("Decoupling: levels j>=n-k depend on h mod 8^k (A2); levels j<J depend on h mod 9^J (A3), 9^J<=8^k")
for k in (3, 4, 5, 6):
    H = 8**k; J = int(k*math.log(8)/math.log(9))
    F = factors(n, H)
    A2 = np.prod(F[n-k:], axis=0); A3 = np.prod(F[:J], axis=0); mid = np.prod(F[J:n-k], axis=0)
    true = (A2*A3).sum(); cs = math.sqrt((A2**2).sum()*(A3**2).sum())
    need = 2.0**(k+J)*4**k/2   # need sum_{h<8^k} A2*A3 below this for a nontrivial bound when middle levels get 2 each
    print("k=%d J=%d  sum A2*A3=%.4g  Cauchy-Schwarz=%.4g  independent guess 8^k(4/pi)^(k+J)=%.4g  needed<%.4g  | mean of middle product / 2^(n-k-J) = %.3g"
          % (k, J, true, cs, H*(4/math.pi)**(k+J), need, mid.mean()/2**(n-k-J)))
