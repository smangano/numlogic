# On the closed language K_M of "processed" tapes (every zero marked, all windows of length M reachable):
# is the level (largest width on the cycle the tape falls into) a finite-state function of the tape read low cell first?
# Two prefixes u, v are equivalent when they allow the same continuations and level(uz) - level(vz) is the same for every z.
# Prints the number of classes among prefixes of each length, estimated with all continuations up to length S.
# usage: resid_K.py START M Lmax S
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
    path = []; seen = {}
    x = t
    while x not in cache and x not in seen:
        seen[x] = len(path); path.append(x); x = step(x)
    if x in cache: lv = cache[x]
    else:
        cyc = path[seen[x]:]; lv = max(len(y) for y in cyc)
    for y in path: cache[y] = lv
    return lv
def okprefix(u):            # every window of '^'+u of length <= M is a reachable factor
    s = '^' + u
    w = s[-M:]
    return w in FAC[len(w)]
def oktape(u):
    s = '^' + u + '$'; w = s[-M:]
    return w in FAC[len(w)]
# continuations: all z with u+z a legal tape; enumerate by DFS with the window check
def conts(u, S):
    res = []
    def rec(z):
        if z and z[-1] == '1' and oktape(u + z): res.append(z)
        if len(z) < S:
            for ch in '1:':
                if okprefix(u + z + ch): rec(z + ch)
    rec('')
    return res
prefs = ['']
for L in range(1, Lmax + 1):
    prefs = [u + ch for u in prefs for ch in '1:' if okprefix(u + ch)]
    sig = collections.defaultdict(list)
    for u in prefs:
        zs = conts(u, S)
        if not zs: key = ()
        else:
            lv = [(z, level(u + z)) for z in zs]
            base = lv[0][1]
            key = tuple((z, l - base) for z, l in lv)
        sig[key].append(u)
    wst = collections.defaultdict(set)
    for key, us in sig.items():
        for u in us: wst[('^' + u)[-(M - 1):]].add(key)
    print(f"prefix length {L}: {len(prefs)} legal prefixes, {len(sig)} classes, {len(wst)} window states, most classes sharing one window state: {max(len(v) for v in wst.values())}", flush=True)
