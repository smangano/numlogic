"""Delayed parity coverage (Codex, board 2026-12-15 16:12).
X has base-four digits in {0,1}; write X = X_t + 4^t V with X_t the low t digits.
Then T^(2t)(2X) = a + b V with a = T^(2t)(2 X_t), b = 2*3^s, s = odd ticks among the first 2t of 2 X_t.
For each t this prints the largest m such that {a + b V mod 2^m} is every residue,
(i) with V = 0 only, (ii) with V over all digit strings (V mod 2^m matters only).
Run: python3 cover.py 22"""
import sys, numpy as np

def tables(t):
    """a mod 2^64 and s for all 2^t prefixes, vectorised over prefixes (exact while values fit in uint64)."""
    n = 1 << t
    e = np.arange(n, dtype=np.uint64)
    X = np.zeros(n, dtype=np.uint64)
    for i in range(t): X |= ((e >> np.uint64(i)) & np.uint64(1)) << np.uint64(2 * i)
    y = X << np.uint64(1); s = np.zeros(n, dtype=np.int64)
    for _ in range(2 * t):
        odd = (y & np.uint64(1)).astype(bool)
        y = np.where(odd, (np.uint64(3) * y + np.uint64(1)) >> np.uint64(1), y >> np.uint64(1)); s += odd
    return y, s

def check_small():
    def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
    for t in (3, 5):
        y, s = tables(t)
        for e in range(1 << t):
            X = sum(((e >> i) & 1) << (2 * i) for i in range(t)); z = 2 * X; c = 0
            for _ in range(2 * t): c += z % 2; z = T(z)
            assert int(y[e]) == z and int(s[e]) == c
            for V in (1, 5, 17):
                w = 2 * (X + 4**t * V)
                for _ in range(2 * t): w = T(w)
                assert w == z + 2 * 3**c * V

if __name__ == "__main__":
    check_small(); print("identity T^(2t)(2X) = a + 2*3^s*V checked for t = 3, 5")
    print(" t | largest m covered with V=0 | with all V | prefixes 2^t")
    for t in range(2, int(sys.argv[1]) + 1):   # values stay below 2*3^(2t) < 2^64 for t <= 19; above that only residues are used
        y, s = tables(t)
        m0 = 0
        for m in range(1, 40):
            if len(np.unique(y & np.uint64((1 << m) - 1))) < (1 << m): break
            m0 = m
        m1 = 0
        for m in range(1, 34):
            mask = np.uint64((1 << m) - 1)
            Vs = np.array([sum(((v >> i) & 1) << (2 * i) for i in range((m + 1) // 2)) for v in range(1 << ((m + 1) // 2))], dtype=np.uint64)
            b = (np.uint64(2) * np.array([pow(3, int(c), 1 << 62) for c in range(2 * t + 1)], dtype=np.uint64))[s]
            seen = np.zeros(1 << m, dtype=bool)
            for V in Vs:
                seen[((y + b * V) & mask).astype(np.int64)] = True
                if seen.all(): break
            if not seen.all(): break
            m1 = m
            if (1 << m) * len(Vs) > 3e8: break
        print("%2d | %2d | %2d | %d" % (t, m0, m1, 1 << t))
