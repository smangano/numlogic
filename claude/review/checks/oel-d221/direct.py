"""Review of D2.21. (1) A reader read directly off W. (2) What the frozen ordering picks with three states.
(3) Smallest window that survives, by width. Python only, samples where stated.
Run from orbit-evolution-lab: python3 -B -S ../claude/review/checks/oel-d221/direct.py"""
import sys, time
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path.cwd()))
from oel import d220search, d221, d221search as S, scanner
task, plan = d221.inputs(); T = scanner.table(task["rows"])
args = d220search.search(task["rows"], plan)["args"]; block, ctr = args["blocks"][1], args["counter"]
image = dict(block["map"]); J = block["length"]
print("W:", image)
# (1) states = (residue, position inside the inserted word); follow W's own letters, stop at the first mismatch
ids = {(s, i): k for k, (s, i) in enumerate(product(sorted(image), range(J)))}
back = {a % 4: (r, a >> 2) for r, a in image.items()}
edges = [-1] * (2 * len(ids))
for (s, i), k in ids.items():
    r, word = back[s]; nxt = ids[(s, i+1)] if i+1 < J else ids[(r, 0)]
    edges[2*k + (word >> i & 1)] = 2*nxt + 1
start = {s: ids[s, 0] for s in image}
live = lambda e, st: sum(S.read(e, q, z, 8) is not None for q in st for z in range(256))
print("direct reader:", len(ids), "states, total", S.total(edges), "gain", S.gain(edges, start, block, 2, True), "live", live(edges, start.values()))
L = lambda x: S.measure(edges, start[x % 4], x >> 2, True)
win = S.readers(2, block, True)["fits"]; He, Hs = win[0]["edges"], dict(zip(sorted(image), win[0]["start"]))
H = lambda x: S.measure(He, Hs[x % 4], x >> 2, True)
xs = [x for x in range(1 << 16) if x % 4 in image]
print("below 2^16: L <= H always", all(L(x) <= H(x) for x in xs), "| floor(L/3) = depth always", all(L(x)//3 == S.depth(block, 2, x) for x in xs), "| L = H on", sum(L(x) == H(x) for x in xs), "of", len(xs))
# (2)
t = time.time(); fits = []; n = 3
for e in product(range(-1, 2*n), repeat=2*n):
    if not S.total(e): continue
    for st in product(range(n), repeat=2):
        g = S.gain(e, dict(zip(sorted(image), st)), block, 2, True)
        if g is not None: fits.append((live(e, st), -g, st, e))
fits.sort(); w = fits[0]; Me, Ms = w[3], dict(zip(sorted(image), w[2]))
M = lambda x: S.measure(Me, Ms[x % 4], x >> 2, True)
print(f"three states, padded: {len(fits)} fits, best live {w[0]} gain {-w[1]} start {w[2]} edges {w[3]} ({time.time()-t:.0f}s); same scores as H below 2^16: {all(M(x) == H(x) for x in xs)}, sum of two best keys {fits[0][:2]}, {fits[1][:2]}")
# (3) smallest j such that every score on the orbit is at most the maximum of the j scores before it
def need(score, n):
    worst = (0, 0)
    for x0 in range(1 << n):
        if x0 % 4 not in image: continue
        x = x0; vals = []; seen = {}
        while x not in seen: seen[x] = 1; vals.append(score(x)); x = scanner.tick(T, x)
        vals += [score(y) for y in list(seen)[list(seen).index(x):]]
        best = -1; last = 0
        for i, v in enumerate(vals):           # a strict record at tick i kills every window j <= i
            if v > best:
                best = v; last = i
        worst = max(worst, (last, x0))
    return worst
for n in (6, 8, 10, 12, 14): print("starts below 2^%d: latest strict record of H at tick (tick, start) %s, of L %s" % (n, need(H, n), need(L, n)), flush=True)
