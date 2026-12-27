"""With a 4th argument J the labels are those of the path of the row with its J low bits dropped (a word that admits J lifts).
Which words of the lift-limit language occur on first-arrival paths of R at wait limit D that reach level K?
Run from experiments/rigidity1494:  python3 -B used.py D K [filter depth].  Nodes (level, ticks since arrival, row); edges carry Codex's labels."""
import sys, collections
from free_bit import scan
from symbolic_lifts import image
D, K = int(sys.argv[1]), int(sys.argv[2]); FD = int(sys.argv[3]) if len(sys.argv) > 3 else 12; N = 8; J = int(sys.argv[4]) if len(sys.argv) > 4 else 0
succ = collections.defaultdict(list); front = {(0, 0, 1)}; seen = set(front)
while front:
    nxt = set()
    for (j, t, y) in front:
        if j == K: continue
        for b in (0, 1):
            z = scan(b, y) // 2
            c = [c for c in (0, 1) if scan(c, y >> J) // 2 == z >> J]; assert len(c) == 1; a = 2 * ((y >> J) % 2) + c[0]
            v = (j + 1, 0, z) if z.bit_length() > j + 1 else ((j, t + 1, z) if t + 1 < D else None)
            if v is None: continue
            succ[(j, t, y)].append((a, v))
            if v not in seen: seen.add(v); nxt.add(v)
    front = nxt
alive = {v for v in seen if v[0] == K}; order = sorted(seen, key=lambda v: (-v[0], -v[1]))
for v in order:
    if any(u in alive for a, u in succ.get(v, ())): alive.add(v)
pred = collections.defaultdict(list)
for v in alive:
    for a, u in succ.get(v, ()):
        if u in alive: pred[u].append((a, v))
print("nodes", len(seen), "on paths to level", K, ":", len(alive), flush=True)
t, dead = image(FD)
def factors(N):
    cur = {(): frozenset(q for q in range(len(t)) if q != dead)}; A = [{()}]
    for L in range(1, N + 1):
        n = {}
        for w, S in cur.items():
            for a in range(4):
                T = frozenset(t[q][a] for q in S) - {dead}
                if T: n[w + (a,)] = T
        cur = n; A.append(set(cur))
    return A
A = factors(N)
W = {v: {()} for v in alive}
for L in range(1, N + 1):
    W2 = {}
    for v in alive:
        s = set()
        for a, u in pred.get(v, ()):
            for w in W[u]: s.add(w + (a,))
        W2[v] = s
    W = W2; used = set().union(*W.values())
    late = set().union(*(s for v, s in W.items() if v[0] >= 16))
    print("length", L, "limit language", len(A[L]), "used on paths", len(used), "used after level 16", len(late), "used but not allowed", len(used - A[L]), flush=True)
