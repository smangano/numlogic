"""ramp.py - climbing certificates for three-state scanning machines.

A certificate is (r, A, a, B, c, p, dj, dt, J0, t0), words written low wire first, with
    F^p( r A^j a B^t c ) = r A^(j+dj) a B^(t+dt) c      for all j >= J0, t >= t0,
where one of dj, dt is negative (that block is used up) and dj|A| + dt|B| > 0 (the width gain of
one round).  Starting with N rounds' worth of the block that is used up, the width rises by
N * (dj|A| + dt|B|), which is proportional to the starting width.

Usage: python3 ramp.py CODE ...            search for a certificate from simple seeds
       python3 ramp.py --check FILE        recheck a list of certificates (ramp_certificates.txt)

Proof of the identity from finitely many checks.  Stack p copies of the scan.  (1) The stack
state after r A^J0 is checked to repeat after one more A, and after a B^t0 to repeat after one
more B; so for j >= J0, t >= t0 the image has the form X u^(j-J0) Y w^(t-t0) Z with fixed words
and |u| = |A|, |w| = |B|.  (2) The identity is checked at the four corners (J0 or J0+1, t0 or t0+1).
If P u^k S = P' A^k S' for k = 0, 1 with |u| = |A| then it holds for every k, which gives all j at
t0 and t0+1, and then all t at each j.
"""
import sys
from payback import dec, roles

def bits(w): return [int(ch) for ch in w]
def val(w): return sum(b << i for i, b in enumerate(w))
def word(x, n=None):
    n = x.bit_length() if n is None else n
    return [(x >> i) & 1 for i in range(n)]

def tick(T, x):
    q = 0; i = 0; y = 0
    while x >> i:
        b = (x >> i) & 1; q2, o = T[q, b]
        if o and i > 0: y |= 1 << (i-1)
        q = q2; i += 1
    for _ in range(3):
        q2, o = T[q, 0]
        if o and i > 0: y |= 1 << (i-1)
        q = q2; i += 1
    return y

def power(T, x, p):
    for _ in range(p): x = tick(T, x)
    return x

def stack_state(T, p, w):
    """States of p stacked scans after the bottom one has read the word w (low first)."""
    st = [0]*p; started = [False]*p
    for b in w:
        cur = b
        for k in range(p):
            q2, o = T[st[k], cur]; st[k] = q2
            if not started[k]: started[k] = True; break
            cur = o
    return tuple(st), tuple(started)

def check(T, cert):
    r, g, a, v, c, p, dj, dt, J0, t0 = cert
    gain = dj*len(g) + dt*len(v)
    if gain <= 0 or not (dj < 0 or dt < 0) or c[-1] != 1 or J0+dj < 0 or t0+dt < 0: return False
    # (1) loops of the stack state; all p scans must have started
    s1 = stack_state(T, p, r + g*J0); s2 = stack_state(T, p, r + g*(J0+1))
    if s1 != s2 or not all(s1[1]): return False
    for j in (J0, J0+1):
        s1 = stack_state(T, p, r + g*j + a + v*t0); s2 = stack_state(T, p, r + g*j + a + v*(t0+1))
        if s1 != s2: return False
    # (2) four corners
    for j in (J0, J0+1):
        for t in (t0, t0+1):
            if power(T, val(r + g*j + a + v*t + c), p) != val(r + g*(j+dj) + a + v*(t+dt) + c): return False
    return True

def factor(w, maxpre=6, maxper=4):
    """Candidate splits of a word into r g^j rest with a long periodic run near the bottom."""
    out = []
    for i in range(maxpre+1):
        for L in (1, 2, 3, 4)[:maxper]:
            g = w[i:i+L]
            if len(g) < L: continue
            j = 0
            while w[i+j*L:i+(j+1)*L] == g: j += 1
            if j >= 6: out.append((w[:i], g, j, w[i+j*L:]))
    return out

def top(rest, maxa=8, maxper=8, maxc=8):
    out = []
    for la in range(maxa+1):
        for L in range(1, maxper+1):
            v = rest[la:la+L]
            if len(v) < L: continue
            t = 0
            while rest[la+t*L:la+(t+1)*L] == v: t += 1
            c = rest[la+t*L:]
            if t >= 3 and 1 <= len(c) <= maxc: out.append((rest[:la], v, t, c))
    return out

SEEDS = [lambda n: [0]*n+[1], lambda n: [1]+[0]*n+[1], lambda n: [1]*n, lambda n: [0]+[1]*n,
         lambda n: [1,1,1]+[0]*n+[1], lambda n: [0,1]*n, lambda n: [0]*n+[1,0,0,1], lambda n: [1]+[1,0]*n+[1],
         lambda n: [0]*n+[1,1], lambda n: [0]*n+[1,0,1], lambda n: [1,1]+[0]*n+[1]]

def find(T, n=48, ticks=(14, 15, 16, 17, 18, 19)):
    for seed in SEEDS:
        x = val(seed(n)); orb = [x]
        for _ in range(max(ticks)+1): orb.append(tick(T, orb[-1]))
        for tk in ticks:
            w = word(orb[tk])
            for r, g, j, rest in factor(w):
                for a, v, t, c in top(rest):
                    for p in range(1, 9):
                        for mu in range(1, 9):
                            if mu*len(g) != p: continue
                            for m in range(1, 9):
                                if not (p < m*len(v) <= 2*p): continue
                                if j-1-mu < 2: continue
                                for J0, t0 in ((min(j-2, 8), max(0,min(t-2, 4))), (min(j-2,12), max(0,min(t-2,6)))):
                                    cert = (r, g, a, v, c, p, -mu, m, J0, t0)
                                    if J0 >= mu and check(T, cert): return cert
    return None

def show(cert):
    r, g, a, v, c, p, dj, dt, J0, t0 = cert
    s = lambda w: ''.join(map(str, w)) or '-'
    used = -dj*len(g) if dj < 0 else -dt*len(v)
    return f"r={s(r)} A={s(g)} a={s(a)} B={s(v)} c={s(c)} p={p} dj={dj} dt={dt} J0={J0} t0={t0} gain={dj*len(g)+dt*len(v)} per {used} wires used"

def parse(line):
    d = dict(kv.split('=') for kv in line.split()[1:11])
    w = lambda s: [] if s == '-' else bits(s)
    return int(line.split()[0]), (w(d['r']), w(d['A']), w(d['a']), w(d['B']), w(d['c'])) + tuple(int(d[k]) for k in ('p', 'dj', 'dt', 'J0', 't0'))

def recheck(path):
    """Check each listed certificate, then confirm the identity on a grid and the climb over 25 rounds."""
    done = 0
    for line in open(path):
        code, cert = parse(line)
        r, g, a, v, c, p, dj, dt, J0, t0 = cert
        T = dec(code)
        assert roles(T) is not None and check(T, cert), code
        for j in range(J0, J0+8):
            for t in range(t0, t0+8):
                assert power(T, val(r+g*j+a+v*t+c), p) == val(r+g*(j+dj)+a+v*(t+dt)+c), (code, j, t)
        N = 25
        j, t = (J0 - dj*N, t0) if dj < 0 else (J0, t0 - dt*N)
        if dj < 0 and dt < 0: j, t = J0 - dj*N, t0 - dt*N
        x = val(r+g*j+a+v*t+c)
        assert power(T, x, p*N).bit_length() - x.bit_length() == (dj*len(g)+dt*len(v))*N, code
        done += 1
    print(done, "certificates verified")

if __name__ == "__main__":
    if sys.argv[1] == "--check":
        recheck(sys.argv[2]); sys.exit()
    for code in map(int, sys.argv[1:]):
        T = dec(code); cert = find(T)
        print(code, show(cert) if cert else None, flush=True)
