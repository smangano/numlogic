"""Climbing certificates for n-state scanners (same identity and proof as claude/machines/ramp.py)."""
import sys
N = 4
def dec(code, n=None):
    n = n or N; T = {}
    for q in range(n):
        for b in range(2):
            v = code % (2*n); code //= 2*n; T[q, b] = (v//2, v & 1)
    return T
def val(w): return sum(b << i for i, b in enumerate(w))
def word(x): return [(x >> i) & 1 for i in range(x.bit_length())]
def tick(T, x):
    q = 0; i = 0; y = 0
    while x >> i:
        b = (x >> i) & 1; q2, o = T[q, b]
        if o and i > 0: y |= 1 << (i-1)
        q = q2; i += 1
    for _ in range(N):
        q2, o = T[q, 0]
        if o and i > 0: y |= 1 << (i-1)
        q = q2; i += 1
    return y
def power(T, x, p):
    for _ in range(p): x = tick(T, x)
    return x
def stack_state(T, p, w):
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
    if dj*len(g) + dt*len(v) <= 0 or not (dj < 0 or dt < 0) or c[-1] != 1 or J0+dj < 0 or t0+dt < 0: return False
    s1 = stack_state(T, p, r + g*J0); s2 = stack_state(T, p, r + g*(J0+1))
    if s1 != s2 or not all(s1[1]): return False
    for j in (J0, J0+1):
        if stack_state(T, p, r + g*j + a + v*t0) != stack_state(T, p, r + g*j + a + v*(t0+1)): return False
    for j in (J0, J0+1):
        for t in (t0, t0+1):
            if power(T, val(r + g*j + a + v*t + c), p) != val(r + g*(j+dj) + a + v*(t+dt) + c): return False
    return True
def match(w, r, g, a, v, c):
    out = []
    if w[:len(r)] != r: return out
    i = len(r); j = 0
    while True:
        rest = w[i:]
        if rest[:len(a)] == a:
            k = len(a); t = 0
            while True:
                if rest[k:] == c: out.append((j, t))
                if rest[k:k+len(v)] == v: k += len(v); t += 1
                else: break
        if w[i:i+len(g)] == g: i += len(g); j += 1
        else: break
    return out
def splits(w):
    out = []
    for i in range(0, 7):
        for L in range(1, 7):
            g = w[i:i+L]; j = 0
            while w[i+j*L:i+(j+1)*L] == g: j += 1
            if j < 3: continue
            rest = w[i+j*L:]
            for la in range(0, 9):
                for Lv in range(1, 9):
                    v = rest[la:la+Lv]
                    if len(v) < Lv: continue
                    t = 0
                    while rest[la+t*Lv:la+(t+1)*Lv] == v: t += 1
                    c = rest[la+t*Lv:]
                    if t >= 3 and 1 <= len(c) <= 10: out.append((w[:i], g, rest[:la], v, c, j, t))
    return out
def find(T, seeds, ticks=(8, 11, 14, 17, 20, 26), pmax=24):
    for sw in seeds:
        x = val(sw); orb = [x]
        for _ in range(max(ticks)+pmax+1): orb.append(tick(T, orb[-1]))
        for tk in ticks:
            for r, g, a, v, c, j, t in splits(word(orb[tk])):
                for p in range(1, pmax+1):
                    for j2, t2 in match(word(orb[tk+p]), r, g, a, v, c):
                        dj = j2-j; dt = t2-t
                        if dj*len(g)+dt*len(v) <= 0 or not (dj < 0 or dt < 0): continue
                        for b in (2, 4, 8):
                            cert = (r, g, a, v, c, p, dj, dt, max(0, -dj)+b, max(0, -dt)+b)
                            if check(T, cert): return cert
    return None
def show(cert):
    r, g, a, v, c, p, dj, dt, J0, t0 = cert
    s = lambda w: ''.join(map(str, w)) or '-'
    return f"r={s(r)} A={s(g)} a={s(a)} B={s(v)} c={s(c)} p={p} dj={dj} dt={dt} J0={J0} t0={t0}"
def work(line):
    f = line.split(); code = int(f[0]); head, L, g = int(f[5]), int(f[6]), int(f[7])
    T = dec(code); gw = [(g >> i) & 1 for i in range(L)]
    seeds = [([1] if head else []) + gw*(40//L) + [1]]
    import signal
    def onalarm(*a): raise TimeoutError
    signal.signal(signal.SIGALRM, onalarm); signal.alarm(int(sys.argv[4]) if len(sys.argv) > 4 else 6)
    try: cert = find(T, seeds)
    except TimeoutError: cert = None
    signal.alarm(0)
    return code, (show(cert) if cert else None)
if __name__ == "__main__":
    from multiprocessing import Pool
    lines = [l for l in open(sys.argv[1]) if l.split()[1] == '0' and int(l.split()[2]) >= 6]
    lines = lines[int(sys.argv[2]):int(sys.argv[3])]
    with Pool(4) as p:
        for code, s in p.imap(work, lines, chunksize=10): print(code, s, flush=True)
