"""permutive.py - the low pair graph in parity coordinates, and tests of permutivity.

A residue x mod 2^k is the same thing as its first k shortcut-Collatz parities (p_0 .. p_{k-1}).  One pair with
control a sends the word (p_0 .. p_{k-1}) to (p_2 .. p_{k-1}, b, u).  This script tabulates b and u for every
vertex and control and tests, for each input coordinate (the control a and each letter p_i), how often flipping that
coordinate alone flips b and flips u.  A coordinate that flips an output letter every time is called permutive.

  python3 -B permutive.py KMIN KMAX
"""
import sys, numpy as np

def tables(k):
    Q = 1 << k; L = np.arange(Q, dtype=np.int64)
    Tv = lambda x: np.where(x % 2 == 0, x // 2, (3 * x + 1) // 2)
    # word[x] = integer whose bit j is the parity after j ticks
    word = np.zeros(Q, dtype=np.int64); t = L.copy()
    for j in range(k):
        word |= (t % 2) << j; t = Tv(t) % Q if False else Tv(t)
        t = t % (1 << (k - j - 1)) if k - j - 1 > 0 else t * 0   # only the low bits matter for later parities
    inv = np.zeros(Q, dtype=np.int64); inv[word] = L
    assert len(np.unique(word)) == Q
    guard = (L % 2 == 1) & (3 * L + 1 >= 2 * Q)
    x1 = Tv(L); nxt = [Tv(x1 % Q) % Q, Tv((x1 + Q // 2) % Q) % Q]
    return Q, L, word, inv, guard, nxt

def run(k):
    Q, L, word, inv, guard, nxt = tables(k)
    b = [(word[n] >> (k - 2)) & 1 for n in nxt]; u = [(word[n] >> (k - 1)) & 1 for n in nxt]
    # consistency: the new word begins with the old word shifted by two letters
    for a in (0, 1): assert np.array_equal(word[nxt[a]] & ((1 << (k - 2)) - 1), word >> 2)
    out = ["control a: flips b %.4f, flips u %.4f" % (np.mean(b[0] != b[1]), np.mean(u[0] != u[1]))]
    rows = []
    for i in range(k):
        y = inv[word ^ (1 << i)]                       # the vertex whose word differs in letter i only
        fb = np.mean([np.mean(b[a] != b[a][y]) for a in (0, 1)]); fu = np.mean([np.mean(u[a] != u[a][y]) for a in (0, 1)])
        rows.append((i, fb, fu))
    out.append("letter i: (i, share of flips of b, share of flips of u): " + " ".join("(%d %.3f %.3f)" % r for r in rows))
    return out

if __name__ == "__main__":
    for k in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        print("k=%d" % k); [print("  " + s) for s in run(k)]
