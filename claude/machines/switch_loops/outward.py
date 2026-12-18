"""outward.py - paths from residue 0 to a positive loop that follow one rational number.

Idea.  From 0 the first floor(k/2) pairs only load bits: on a multiple of 4 a pair is L -> L/4 + a*Q/4.  So 0 reaches,
at any cost, every residue whose bits at positions k-1, k-3, ... are all 0.  Take a rational rho whose binary digits
vanish on one parity class of positions (digits periodic).  Its residue mod 2^k is then loadable for k of one parity.
After loading, follow the Collatz orbit of rho.  It ends in a rational cycle.  If each pair of the orbit is a legal
edge at width k (same bit conditions as for loops), and the cycle has more odd than even ticks, then 0 reaches a
positive loop at width k.  Everything is checked here by exact replay from 0.

  python3 -B outward.py search JMAX KMAX     try rho = -(c + 4^t * B/(4^j - 1)) * 2^e style candidates, print good widths
  python3 -B outward.py small KMAX N         every loadable n/D with |n| <= N*D, D = v*3^a for small v: orbit and good widths
  python3 -B outward.py show NUM DEN K       replay one candidate at one width and print the control word

Outcome (15 December 2026): no candidate gives a path at any width tested.  See notes/switch-loops.md.
"""
import sys, itertools, math
from fractions import Fraction

def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
def Tq(x):  # on rationals with odd denominator
    return x / 2 if x.numerator % 2 == 0 else (3 * x + 1) / 2
def step(L, a, Q):
    if a == 0 and L % 2 == 1 and 3 * L + 1 >= 2 * Q: return None
    M = (T(L) + a * (Q // 2)) % Q
    return T(M) % Q, (L % 2) + (M % 2) - 1

def orbit(rho, limit=4000):
    """Pair-start points of the orbit of rho up to the first repeat: (points, index where the loop starts)."""
    pts = []; seen = {}; x = rho
    while x not in seen:
        if len(pts) > limit: return None
        seen[x] = len(pts); pts.append(x); x = Tq(Tq(x))
    return pts, seen[x]

def res(x, Q): return x.numerator * pow(x.denominator, -1, Q) % Q

def path(rho, k, orb=None):
    """Control word from 0 to the loop at width k, with the loop's controls and weight, or None."""
    Q = 1 << k
    pts, s = orb or orbit(rho)
    L0 = res(rho, Q)
    if any(L0 >> i & 1 for i in range(k - 1, -1, -2)): return None        # not loadable
    r = k // 2
    load = [L0 >> (k - 2 * r + 2 * i) & 1 for i in range(r)]              # first control ends lowest
    # replay loading from 0
    x = 0
    for a in load:
        st = step(x, a, Q)
        if st is None: return None
        x = st[0]
    if x != L0: return None
    ctrl = list(load); R = [res(p, Q) for p in pts]; wt_loop = 0; loopc = []
    for i in range(len(pts)):
        nxt = R[i + 1] if i + 1 < len(pts) else R[s]
        for a in (0, 1):
            st = step(R[i], a, Q)
            if st and st[0] == nxt: break
        else: return None
        if i < s: ctrl.append(a)
        else: loopc.append(a); wt_loop += st[1]
    if wt_loop <= 0: return None
    return ctrl, loopc, wt_loop, R[s]

def replay(k, ctrl, x=0):
    Q = 1 << k; w = 0
    for a in ctrl:
        st = step(x, a, Q); assert st is not None
        x, w = st[0], w + st[1]
    return x, w

def candidates(jmax, tmax):
    """Rationals whose binary digits are zero at all odd positions (then also twice those)."""
    seen = set()
    for j in range(1, jmax + 1):
        for B in range(1, 1 << j):
            Bv = sum(1 << (2 * i) for i in range(j) if B >> i & 1)
            for t in range(0, tmax + 1):
                for c in range(1 << t):
                    cv = sum(1 << (2 * i) for i in range(t) if c >> i & 1)
                    rho = cv - Fraction(Bv * 4 ** t, 4 ** j - 1)
                    for e in (1, 2):
                        x = rho * e
                        if x not in seen: seen.add(x); yield x

if __name__ == "__main__":
    if sys.argv[1] == "search":
        jmax, kmax = int(sys.argv[2]), int(sys.argv[3]); tmax = int(sys.argv[4]) if len(sys.argv) > 4 else 0
        for rho in candidates(jmax, tmax):
            orb = orbit(rho)
            if orb is None: continue
            pts, s = orb
            odd = sum((p.numerator % 2) + (Tq(p).numerator % 2) for p in pts[s:])
            if odd <= len(pts) - s: continue
            good = [k for k in range(5, kmax + 1) if path(rho, k, orb)]
            if good:
                print("rho=%s  transient pairs %d  loop pairs %d through %s  widths %s (%d)" % (rho, s, len(pts) - s, pts[s], good[:16], len(good)), flush=True)
    elif sys.argv[1] == "small":
        kmax, N = int(sys.argv[2]), int(sys.argv[3]); tot = pos_n = 0
        def altzero(x, nb=600):
            r = res(x, 1 << nb); ev = sum(1 << i for i in range(0, nb, 2))
            return (r & (ev << 1)) == 0 or (r & ev) == 0
        for v in (1, 5, 7, 11, 13, 17, 23, 29, 37, 43, 47, 59, 61, 65, 79, 85, 179, 295, 473):
            for a in range(6):
                D = v * 3 ** a
                if D == 1: continue
                for n in range(-N * D, N * D + 1):
                    if n == 0 or math.gcd(n, D) != 1: continue
                    x = Fraction(n, D)
                    if not altzero(x): continue
                    tot += 1; orb = orbit(x, limit=60)
                    if orb is None: continue
                    pts, s = orb
                    if sum((p.numerator % 2) + (Tq(p).numerator % 2) for p in pts[s:]) <= len(pts) - s: continue
                    pos_n += 1; good = [k for k in range(5, kmax + 1) if path(x, k, orb)]
                    print("rho=%s transient %d loop %d through %s widths %s" % (x, s, len(pts) - s, pts[s], good), flush=True)
        print("loadable rationals: %d, with a positive loop within 60 pairs: %d" % (tot, pos_n))
    else:
        rho = Fraction(int(sys.argv[2]), int(sys.argv[3])); k = int(sys.argv[4])
        p = path(rho, k); assert p, "no path at this width"
        ctrl, loopc, wl, v = p
        x, w = replay(k, ctrl); assert x == v
        y, w2 = replay(k, loopc, v); assert y == v and w2 == wl > 0
        print("k=%d  0 to %d: %s (%+d)   loop %s (%+d)" % (k, v, "".join(map(str, ctrl)), w, "".join(map(str, loopc)), wl))
