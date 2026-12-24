# Local search for processed tapes of the window language K_M with a large deficit (largest future width - width).
# usage: hill_K.py START M WIDTH restarts iters seed
import sys, json, random
from ucore import T
start, M, W, R, IT, sd = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
random.seed(sd)
FAC = {int(k): set(v) for k, v in json.load(open(f'fac_{start}.json')).items()}
def step(t):
    q = start; out = []; i = 0; n = len(t)
    while i < n or q != 'C':
        b = 1 if (i < n and t[i] == '1') else 0
        q2, o = T[q, b]
        if i > 0: out.append('1' if o else ':')
        q = q2; i += 1
    while out and out[-1] != '1': out.pop()
    return ''.join(out)
def deficit(t):
    seen = set(); m = len(t); x = t
    while x not in seen:
        seen.add(x); m = max(m, len(x)); x = step(x)
    return m - len(t)
def inlang(t):
    s = '^' + t + '$'
    return all(s[i:i + M] in FAC[M] for i in range(len(s) - M + 1))
def random_tape():
    # random walk through legal windows
    while True:
        u = ''
        while len(u) < W:
            opts = [ch for ch in '1:' if ('^' + u + ch)[-M:] in FAC[min(M, len(u) + 2)]]
            if not opts: break
            u += random.choice(opts + (['1'] if '1' in opts else []))
        if len(u) == W and u[-1] == '1' and inlang(u): return u
best = (-1, '')
for r in range(R):
    t = random_tape(); cur = deficit(t)
    for it in range(IT):
        i = random.randrange(W - 1); L = random.choice([1, 1, 2, 3, 4, 6])
        seg = ''.join(random.choice('1:') for _ in range(L))
        u = t[:i] + seg + t[i + L:]
        u = u[:W - 1] + '1' if len(u) >= W else u
        if len(u) != W or u == t or not inlang(u): continue
        d = deficit(u)
        if d >= cur: cur, t = d, u
    if cur > best[0]: best = (cur, t)
    print(f"  restart {r}: deficit {cur}", flush=True)
print(f"start {start} K_{M} width {W}: largest deficit found {best[0]} at {best[1]}")
