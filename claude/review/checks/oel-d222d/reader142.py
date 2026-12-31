"""Reader 142 on 13820: evidence that no charges >= 1 and fees >= 0 work. One repeated
word and four small inputs, counted here from the table and decided by Z3."""
import z3
code, dst = 13820, [1, 1, 2, 2, 1, 0]
R = [((code//6**i % 6)//2, (code//6**i % 6) % 2) for i in range(6)]
def tick(x):
    q = y = 0
    for j in range(x.bit_length()+2): q, o = R[2*q + (x >> j & 1)]; y |= o << j
    return y >> 1
def count(x):
    a, v = 0, [0]*9
    while x: i = 2*a+(x & 1); v[i] += 1; a = dst[i]; x >>= 1
    v[6+a] += 1; return v
W = [z3.Real(f"w{i}") for i in range(9)]
def cycle(v):
    """v v v ... through 8 scanners and 9 readers until the joint state repeats at the end of a copy: counts per cycle."""
    q, a, t, seen, r = [0]*8, [0]*9, [[0]*6 for _ in range(9)], {}, 0
    while True:
        key = tuple(q+a)
        if r*len(v) >= 8:
            if key in seen: return [[x-y for x, y in zip(t[i], seen[key][i])] for i in range(9)]
            seen[key] = [u[:] for u in t]
        for j, b in enumerate(map(int, v)):
            for i in range(min(9, r*len(v)+j+1)):
                k = 2*a[i]+b; t[i][k] += 1; a[i] = dst[k]
                if i < 8: q[i], b = R[2*q[i]+b]
        r += 1
C = {v: cycle(v) for v in ["11100111111000011011000110111"]}
def refuted(words, xs):
    """No charges >= 1, fees >= 0 meet every listed comparison. A word stands for v^k with k as large as the charges need."""
    S = z3.Solver(); S.add(*[w >= 1 for w in W[:6]], *[w >= 0 for w in W[6:]])
    for v in words:
        c = C[v]; S.add(z3.Or(*[z3.Sum([(a-b)*w for a, b, w in zip(c[8], c[i], W)]) <= 0 for i in range(8)]))
    for x in xs:
        o = [x]
        for _ in range(8): o.append(tick(o[-1]))
        c = [count(y) for y in o]
        S.add(z3.Or(*[z3.Sum([(a-b)*w for a, b, w in zip(c[8], c[i], W)]) <= 0 for i in range(8)]))
    return S.check() == z3.unsat
v, xs = "11100111111000011011000110111", (6, 10, 11, 13)      # shrunk from loop.py's list
print("counts per cycle, rows 0..8:", C[v])
print("word alone:", refuted([v], []), " inputs alone:", refuted([], xs), " together:", refuted([v], xs))
# the same counts directly from ticks of the number v^k (low digit first): growth per extra copy
def count(k):
    x = sum(1 << i for i, b in enumerate(v*k) if b == "1"); o = [x]
    for _ in range(8): o.append(tick(o[-1]))
    out = []
    for y in o:
        a, c = 0, [0]*6
        while y: i = 2*a+(y & 1); c[i] += 1; a = dst[i]; y >>= 1
        out.append(c)
    return out
print("direct ticks agree:", [[(a-b)//30 for a, b in zip(p, q)] for p, q in zip(count(60), count(30))] == C[v])
