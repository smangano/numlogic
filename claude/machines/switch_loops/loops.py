"""loops.py - positive loops of the low pair graph of the carry switch that follow a rational cycle of shortcut Collatz.

The low pair graph at width k (notes/switch-zero.md): vertices are residues L mod Q = 2^k; for a control a in {0,1},
M = (T(L) + a*Q/2) mod Q and N = T(M) mod Q, with a = 0 forbidden when L is odd and 3L+1 >= 2Q.
The edge L -> N has weight parity(L) + parity(M) - 1.

A parity word of 2n ticks with more than n odd ticks has a unique rational cycle point r of T.  loop(word, k)
tests directly, with exact integers, whether the residues of that cycle at the pair starts form a legal closed
walk at width k, and returns its controls.  Its weight is then (odd ticks) - n > 0.

Run from this directory:
  python3 -B loops.py table 6 400     every word of up to 6 pairs, the widths 5..400 where it gives a loop, and the widths left uncovered
  python3 -B loops.py classes 8 73080 words whose period divides 73080, their residue classes, and the classes left uncovered
  python3 -B loops.py list 6 5 26     lines "k residue word", one vertex of every loop found at each width (give the first two columns to component.c)
"""
import sys, itertools, math

def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2

def step(L, a, Q):
    if a == 0 and L % 2 == 1 and 3 * L + 1 >= 2 * Q: return None
    M = (T(L) + a * (Q // 2)) % Q
    return T(M) % Q, (L % 2) + (M % 2) - 1

def cycle_point(word):
    """(b, v): the cycle point of T with this parity word is the rational b / v, v odd."""
    a, b, d = 1, 0, 0
    for p in word:
        if p: a, b = 3 * a, 3 * b + (1 << d)
        d += 1
    return b, (1 << d) - a

def loop(word, k, bv=None):
    """Controls of the closed walk through the pair-start residues of the rational cycle, or None."""
    b, v = bv or cycle_point(word)
    K = k + len(word) + 4; r = b * pow(v, -1, 1 << K) % (1 << K)
    Q = 1 << k; x = r; starts = []
    for i, p in enumerate(word):
        if i % 2 == 0: starts.append(x % Q)
        assert x % 2 == p
        x = T(x) % (1 << K)           # exact modulo 2^(K-i-1), which stays above 2^k
    n = len(starts); ctrl = ""; wt = 0
    for i in range(n):
        for a in (0, 1):
            s = step(starts[i], a, Q)
            if s and s[0] == starts[(i + 1) % n]: ctrl += str(a); wt += s[1]; break
        else: return None
    assert wt == sum(word) - n > 0
    return ctrl, starts

def words(nmax):
    """Words with more odd than even ticks, one per rotation by whole pairs, not a repetition of a shorter word."""
    for n in range(1, nmax + 1):
        for w in itertools.product((0, 1), repeat=2 * n):
            if sum(w) <= n: continue
            if min(w[2 * j:] + w[:2 * j] for j in range(n)) != w: continue
            if any(w == w[2 * j:] + w[:2 * j] for j in range(1, n)): continue
            yield w

def order2(v):
    v = abs(v)
    if v == 1: return 1
    m, x = 1, 2 % v
    while x != 1: x = x * 2 % v; m += 1
    return m

def name(w): return "".join(map(str, w))

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "table":
        nmax, kmax = int(sys.argv[2]), int(sys.argv[3]); seen = set()
        for w in words(nmax):
            bv = cycle_point(w); good = [k for k in range(5, kmax + 1) if loop(w, k, bv)]
            if good:
                g = math.gcd(*bv); seen.update(good)
                print(name(w), "weight %+d" % (sum(w) - len(w) // 2), "point %d/%d" % (bv[0] // g, bv[1] // g), "widths", good[:12], "... %d in all" % len(good))
        print("widths from 5 to %d with no loop from these words:" % kmax, [k for k in range(5, kmax + 1) if k not in seen])
    elif mode == "classes":
        nmax, D = int(sys.argv[2]), int(sys.argv[3]); fam = []
        for w in words(nmax):
            b, v = cycle_point(w); g = math.gcd(b, v); vr = abs(v // g)
            if vr == 1 or pow(2, D, vr) != 1: continue
            m = order2(vr); k0 = abs(b).bit_length() + 2 * len(w) + 2 * m + 8
            g1 = {k % m for k in range(k0, k0 + m) if loop(w, k, (b, v))}
            g2 = {k % m for k in range(k0 + m, k0 + 2 * m) if loop(w, k, (b, v))}
            assert g1 == g2
            if g1: fam.append((m, name(w), sum(w) - len(w) // 2, "%d/%d" % (b // g, v // g), sorted(g1), k0))
        fam.sort(); need = set(range(D)); chosen = []
        sets = [(f, {k for k in range(D) if k % f[0] in f[4]}) for f in fam]
        while need:
            f, s = max(sets, key=lambda t: len(t[1] & need))
            if not s & need: break
            chosen.append(f); need -= s
        print("period | word | weight | cycle point | classes of k modulo the period | checked from width")
        for f in sorted(chosen): print(" | ".join(map(str, f)))
        print("words with a loop: %d, used: %d, classes modulo %d left uncovered: %d" % (len(fam), len(chosen), D, len(need)))
        print(sorted(need))
    elif mode == "list":
        nmax, ka, kb = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
        for w in words(nmax):
            bv = cycle_point(w)
            for k in range(ka, kb + 1):
                r = loop(w, k, bv)
                if r: print(k, r[1][0], name(w))
