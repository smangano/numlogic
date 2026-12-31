"""payback.py - the one-tick payback test for three-state scanning machines that can widen.

A tick widens the input by one wire exactly when the scan reads the top wire and stops in the
armed state q (q -0-> b -0-> c, b writes a one on 0, c is silent on zeros).  It keeps the width
when it stops in b and shrinks when it stops in c.

Test.  Compute exactly, on the product of two stacked scans, the set E of pairs (s, s') such that
some nonzero input x stops in s and its image F(x) is nonzero and stops in s'.  The machine passes if
    (q,q) is not in E   and   not ((q,b) in E and (b,q) in E).
Then width(x) + f(stop state of x) never increases along an orbit for a suitable f with values in
{-1,0,1}, so every orbit stays within one wire of its starting width and enters a cycle.

Usage: python3 payback.py            (all 864 widening tables, counts by known status)
       python3 payback.py CODE       (one table: roles, E, verdict, f)
"""
import sys, itertools
from collections import Counter

def dec(code, n=3):
    T = {}
    for q in range(n):
        for b in range(2):
            v = code % (2*n); code //= 2*n; T[q, b] = (v//2, v & 1)
    return T

def canonical(T, n=3):
    nxt = 1
    for q in range(n):
        if q >= nxt: return False
        for b in range(2):
            t = T[q, b][0]
            if t > nxt: return False
            if t == nxt: nxt += 1
    return nxt == n

def roles(T):
    """(q,b,c) if the table is finitary and can widen, else None."""
    for q in range(3):
        s = q
        for _ in range(3): s = T[s, 0][0]
        for _ in range(3):
            if T[s, 0][1]: return None
            s = T[s, 0][0]
    for q in range(3):
        b = T[q, 0][0]; c = T[b, 0][0]
        if T[b, 0][1] == 1 and T[c, 0] == (c, 0) and len({q, b, c}) == 3: return q, b, c
    return None

def edges(T):
    q, b, c = roles(T)
    # product state: (s, t, started, tl) ; tl = state of the second scan just after the last one it read
    start = (0, 0, False, None)
    seen = {start}; todo = [start]; E = set()
    def feed2(t, tl, bit):
        t2 = T[t, bit][0]
        return t2, (t2 if bit else tl)
    while todo:
        s, t, st, tl = todo.pop()
        for bit in (0, 1):
            s2, o = T[s, bit]
            if st: t2, tl2 = feed2(t, tl, o)
            else: t2, tl2 = t, tl
            nd = (s2, t2, True, tl2)
            if nd not in seen: seen.add(nd); todo.append(nd)
            if bit == 1:                      # the input may end here
                u, ul = t2, tl2; r = s2
                for _ in range(2):            # flush on zeros
                    r2, o2 = T[r, 0]; u, ul = feed2(u, ul, o2); r = r2
                if ul is not None: E.add((s2, ul))
    return (q, b, c), E

def verdict(T):
    (q, b, c), E = edges(T)
    ok = (q, q) not in E and not ((q, b) in E and (b, q) in E)
    f = None
    if ok:
        w = {q: 1, b: 0, c: -1}
        for vals in itertools.product((-1, 0, 1), repeat=3):
            g = dict(zip((q, b, c), vals))
            if all(w[s] + g[s2] - g[s] <= 0 for s, s2 in E): f = g; break
        assert f is not None
    return ok, (q, b, c), E, f

if __name__ == "__main__":
    if len(sys.argv) > 1:
        T = dec(int(sys.argv[1])); ok, r, E, f = verdict(T)
        print("roles q,b,c =", r); print("E =", sorted(E)); print("passes" if ok else "fails", f)
    else:
        import os
        here = os.path.dirname(os.path.abspath(__file__))
        non = {int(l.split()[0]) for l in open(os.path.join(here, "d3.txt"))}
        C = Counter(); n = 0
        for code in range(6**6):
            T = dec(code)
            if not canonical(T) or roles(T) is None: continue
            n += 1
            st = "escape or open grower" if code in non else "open, cycles in tests" if code in (1494, 14031, 18015) else "cycles"
            C[st, verdict(T)[0]] += 1
        print(n, "tables can widen")
        for k in sorted(C): print(k, C[k])
