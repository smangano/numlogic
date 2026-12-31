"""Codex's saved price for reader 142 on 13820 fails on one 60-bit input."""
R = [((13820//6**i % 6)//2, (13820//6**i % 6) % 2) for i in range(6)]
dst, pay, fee = [1, 1, 2, 2, 1, 0], [64, 4, 40, 4, 56, 4], [3, 0, 7]
def tick(x):
    q = y = 0
    for j in range(x.bit_length()+2): q, o = R[2*q + (x >> j & 1)]; y |= o << j
    return y >> 1
def price(x):
    a = s = 0
    while x: i = 2*a+(x & 1); s += pay[i]; a = dst[i]; x >>= 1
    return s+fee[a]
assert [price(y) for y in (3,)] and tick(3) == 5
for x in (800353990914481856, 1358798930367094464):
    v = [x]
    for _ in range(8): v.append(tick(v[-1]))
    p = [price(y) for y in v]; print(x, x.bit_length(), "bits, prices", p, "fails" if p[8] > max(p[:8]) else "passes")
