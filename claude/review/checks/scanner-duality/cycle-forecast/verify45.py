"""1494: rebuild a cycle point from the parity word printed by count_ck (census of lap 45) and verify it.
Tick F = drop the lowest output bit of the scan G (states 0,1,2; low cell first). The lowest bit of x_t is the parity word's bit t
(read cyclically; both directions are tried). Each state emits different bits for inputs 0 and 1, so column j+1 of the orbit
follows from column j: x_t[j+1] is the input for which the scan of x_t emits x_{t+1}[j] at cell j+1."""
import sys
NX = [[0, 1], [2, 0], [0, 0]]; EM = [[0, 1], [1, 0], [1, 0]]
def F(x):
    q = 0; out = 0; j = 0
    while x >> j or q:
        b = (x >> j) & 1; out |= EM[q][b] << j; q = NX[q][b]; j += 1
    return out >> 1
def rebuild(word, p, flip):
    col = [(word >> (t if not flip else p - 1 - t)) & 1 for t in range(p)]
    st = [0] * p; xs = [0] * p; j = 0
    while True:
        for t in range(p): xs[t] |= col[t] << j
        st = [NX[st[t]][col[t]] for t in range(p)]
        nxt = [col[(t + 1) % p] for t in range(p)]              # x_{t+1}[j] must equal the emission at cell j+1 of x_t
        col = [next(b for b in (0, 1) if EM[st[t]][b] == nxt[t]) for t in range(p)]
        j += 1
        if not any(col) and not any(st): return xs
        if j > 5000: return None
P = 45; pts = [l.split() for l in open(sys.argv[1]) if l.strip()]; orbits = []
for rows, w in pts:
    w = int(w, 16); good = None
    for flip in (False, True):
        xs = rebuild(w, P, flip)
        if xs is None: continue
        x = xs[0]; y = x; per = 0
        for t in range(P):
            y = F(y)
            if y == x and not per: per = t + 1
        if y == x: good = (x, per, flip, xs)
        if good: break
    if not good: print(f"rows {rows} word {w:x}: NOT a cycle point under either reading"); continue
    x, per, flip, xs = good; orb = set(); y = x
    for t in range(per): orb.add(y); y = F(y)
    key = min(orb); new = key not in [o[0] for o in orbits]
    if new: orbits.append((key, orb))
    print(f"rows {rows} word {w:x}: F^45(x) = x, least period {per}, width of x {x.bit_length()}, widths on the cycle {min(v.bit_length() for v in orb)}..{max(v.bit_length() for v in orb)}, cycle #{[o[0] for o in orbits].index(key) + 1}{' (new in this list)' if new else ''}")
print("distinct cycles among the points:", len(orbits))
for k, (key, orb) in enumerate(orbits): print(f" cycle #{k+1}: least member {key:#x}")
