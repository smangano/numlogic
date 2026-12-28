from m11286 import *
import sys
x = 11; orb = []; ds = []
for _ in range(14): orb.append(x); ds.append(Dc(x)); x = F(x)
print("orbit of 11:", orb); print("D:", ds)
N = 1 << int(sys.argv[1])
print("F = Gray o R on all x <", N, ":", all(F(x) == gray(R(x)) for x in range(N)))
img = set(F(x) for x in range(N)); print("F injective below", N, ":", len(img) == N)
print("D(x) = 0 implies R(R(x)) = x:", all(R(R(x)) == x for x in range(1 << 16) if Dc(x) == 0))
# five-count law: 2 D5 <= 6 + 9 (D0 + ... + D4); and what four counts allow
worst = -10**9; arg = None; four = {}
for x in range(N):
    d = []; y = x
    for _ in range(6): d.append(Dc(y)); y = F(y)
    v = 2*d[5] - 9*sum(d[:5])
    if v > worst: worst, arg = v, (x, d)
    if sum(d[:4]) == 0: four[d[4]] = min(four.get(d[4], x), x)
print("max of 2 D5 - 9 sum(D0..D4):", worst, "at", arg)
print("with D0..D3 = 0, values of D4 seen and least seed:", sorted(four.items()))
