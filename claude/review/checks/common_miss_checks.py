"""Two checks for Codex's 15:39 to 16:02 posts.  Imports nothing from the repository.

1. Leading-ones pairs.  For s odd ticks then e even ticks, K = 3^s - 2^(s+e),
   and L with K | 2^L - 1, the seed x = 2^s (2^e - 1)(2^L - 1)/K - 1 satisfies
   T^(s+e) x = x + (2^e - 1) 2^(L-e): the same word with e more leading ones.
   Checked by direct iteration, together with 937 -> 4009 at depth nine.

2. Two finite ranks cover every pair up to a fixed horizon r.  Colour x by
   v2(|(3^s - 2^d) x + c|) mod (r + 1) over all affine branches of depth
   d <= r.  Then colour(T^d x) differs from colour(x) whenever T^d x != x,
   so one of two opposite orders on colours puts T^d x strictly below x.
"""
from itertools import product

def T(x):
    return (3 * x + 1) >> 1 if x & 1 else x >> 1

def order2(K):
    L, v = 1, 2 % K
    while v != 1:
        v = v * 2 % K
        L += 1
    return L

def leading_ones(x):
    b = bin(x)[2:]
    return len(b) - len(b.lstrip("1"))

def pairs():
    y = 937
    for _ in range(9):
        y = T(y)
    assert y == 4009 and bin(4009)[2:] == "11" + bin(937)[2:]
    print("937 -> 4009 in 9 ticks: %s -> %s" % (bin(937)[2:], bin(4009)[2:]))
    for s, e in ((7, 2), (9, 2), (10, 2)):
        K = 3 ** s - 2 ** (s + e)
        assert K > 0 and K % 2 == 1
        L = order2(K)
        x = (2 ** s) * (2 ** e - 1) * (2 ** L - 1) // K - 1
        assert (2 ** s) * (2 ** e - 1) * (2 ** L - 1) % K == 0
        y, odd = x, []
        for _ in range(s + e):
            odd.append(y & 1)
            y = T(y)
        assert odd == [1] * s + [0] * e
        assert y == x + (2 ** e - 1) * 2 ** (L - e)
        same = x.bit_length() == L - e and bin(y)[2:] == "1" * e + bin(x)[2:]
        print("s=%2d e=%2d depth %2d: width %6d, leading ones %2d -> %2d, 3^s/2^(s+2e)=%.4f, same word plus e ones: %s"
              % (s, e, s + e, x.bit_length(), leading_ones(x), leading_ones(y), 3 ** s / 2 ** (s + 2 * e), same))

def branches(r):
    out = []
    for d in range(1, r + 1):
        for word in product((0, 1), repeat=d):
            s, c, p = 0, 0, 1          # 2^j T^j x = 3^s x + c along this parity word
            for j, b in enumerate(word):
                if b:
                    c = 3 * c + 2 ** j
                    s += 1
            out.append((3 ** s - 2 ** d, c))
    return sorted(set(out))

def v2(n):
    return (n & -n).bit_length() - 1

def colour(x, br, r):
    return tuple("zero" if A * x + c == 0 else v2(abs(A * x + c)) % (r + 1) for A, c in br)

def two_ranks(r, N):
    br = branches(r)
    bad = 0
    for x in range(1, N + 1):
        cx, y = colour(x, br, r), x
        for d in range(1, r + 1):
            y = T(y)
            if y != x and colour(y, br, r) == cx:
                bad += 1
    print("horizon r=%d: %d colour coordinates, seeds 1..%d, pairs with equal colours: %d"
          % (r, len(br), N, bad))

if __name__ == "__main__":
    pairs()
    for r in (1, 2, 3, 4):
        two_ranks(r, 20000)
