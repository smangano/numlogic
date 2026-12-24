# Largest deficit (level - width) over ALL tapes of the processed language K_M (no plain zero, every length-M window reachable),
# by width.  level = largest width in the future orbit.  usage: deficit_K.py START M WIDTH
import sys, json
from ucore import T
start, M, W = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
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
def future_max(t):
    path = []; seen = {}; x = t
    while x not in cache and x not in seen:
        seen[x] = len(path); path.append(x); x = step(x)
    if x in cache: m = cache[x]
    else:
        m = max(len(y) for y in path[seen[x]:])
        for y in path[seen[x]:]: cache[y] = m
        path = path[:seen[x]]
    for y in reversed(path):
        m = max(m, len(y)); cache[y] = m
    return m
def okprefix(u):
    s = '^' + u; w = s[-M:]; return w in FAC[len(w)]
def oktape(u):
    s = '^' + u + '$'; w = s[-M:]; return w in FAC[len(w)]
best = {}; cnt = {}
stack = ['']
while stack:
    u = stack.pop()
    if u and u[-1] == '1' and oktape(u):
        d = future_max(u) - len(u); n = len(u)
        cnt[n] = cnt.get(n, 0) + 1
        if d > best.get(n, (-1, ''))[0]: best[n] = (d, u)
    if len(u) < W:
        for ch in '1:':
            if okprefix(u + ch): stack.append(u + ch)
print(f"start {start}, processed tapes of K_{M}: width, number of tapes, largest deficit, an example")
for n in sorted(best): print(f"  {n:3d} {cnt[n]:7d} {best[n][0]:3d}  {best[n][1]}")
