# Same question as resid_K.py, read from the TOP: are two top parts v, v' interchangeable (same legal lower parts u, and
# level(u v) - level(u v') independent of u)?  Counts classes among top parts of each length.
# usage: resid_K_top.py START M Lmax S
import sys, json, collections
from ucore import T
start, M, Lmax, S = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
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
cache = {}
def level(t):
    path = []; seen = {}; x = t
    while x not in cache and x not in seen:
        seen[x] = len(path); path.append(x); x = step(x)
    lv = cache[x] if x in cache else max(len(y) for y in path[seen[x]:])
    for y in path: cache[y] = lv
    return lv
def inlang(t):
    s = '^' + t + '$'
    if len(s) <= M: return s in FAC[len(s)]
    return all(s[i:i + M] in FAC[M] for i in range(len(s) - M + 1))
def oksuffix(v):                    # v + '$' : every window that lies inside it is reachable
    s = v + '$'
    if len(s) <= M: return s in FAC[len(s)]
    return s[:M] in FAC[M]
lows = ['']
for L in range(1, S + 1): lows += [u for u in (a + ch for a in lows if len(a) == L - 1 for ch in '1:') if ('^' + u)[-M:] in FAC[min(M, len(u) + 1)]]
tops = ['1']
for L in range(1, Lmax + 1):
    if L > 1: tops = [ch + v for v in tops for ch in '1:' if oksuffix(ch + v)]
    sig = collections.defaultdict(list)
    for v in tops:
        us = [u for u in lows if inlang(u + v)]
        if not us: key = ()
        else:
            lv = [(u, level(u + v) - len(u)) for u in us]
            base = lv[0][1]
            key = tuple((u, l - base) for u, l in lv)
        sig[key].append(v)
    wst = collections.defaultdict(set)
    for key, vs in sig.items():
        for v in vs: wst[(v + '$')[:M - 1]].add(key)
    print(f"top part of length {L}: {len(tops)} legal, {len(sig)} classes, {len(wst)} window states, most classes sharing one window state: {max(len(x) for x in wst.values())}", flush=True)
