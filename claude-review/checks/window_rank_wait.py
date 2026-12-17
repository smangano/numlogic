"""Numerical instance of Codex's 11:29 construction for a width-1 score.

Score W = number of ones (k = 1, g_0 = 0).  p = 5, residues mod 31, weights
a_u = 6 - popcount(u).  H = segments of L copies of each nonzero 5-bit word u,
repeated a_u times, separated by guard zeros.  x = 2^r H + (2^r - 1) has r odd
ticks.  The claim: popcount(T^d x) - popcount(x) grows linearly in L for every
1 <= d <= r.  Imports nothing from the repository.
"""
def T(x):
    return (3 * x + 1) >> 1 if x & 1 else x >> 1

def build(L, r, guard):
    H, pos = 0, guard + 2 * r
    for u in range(1, 31):
        for _ in range(6 - bin(u).count("1")):
            for _ in range(L):
                H |= u << pos
                pos += 5
            pos += guard
    return H

if __name__ == "__main__":
    r = 6
    for L in (4, 8, 16, 32):
        H = build(L, r, guard=2 * r + 8)
        x = (H << r) + (1 << r) - 1
        y, gains = x, []
        for d in range(1, r + 1):
            assert y & 1
            y = T(y)
            gains.append(bin(y).count("1") - bin(x).count("1"))
        print("L=%2d  width %5d  popcount gain at ticks 1..%d: %s" % (L, x.bit_length(), r, gains))
