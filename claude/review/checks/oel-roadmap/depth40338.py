"""PR 162 / D2.21: how often can the supplied map W be peeled off along orbits of 40338? Finite sample, not a proof."""
from collections import Counter
C = 40338; T = [divmod(C // 6**i % 6, 2) for i in range(6)]
def tick(x):
    q = out = 0
    for i in range(x.bit_length() + 2):
        q, o = T[2*q + (x >> i & 1)]; out |= o << i
    return out >> 1
W = {14: 1, 21: 2}
def depth(x):
    k = 0
    while x % 32 in W: x = 4*(x >> 5) + W[x % 32]; k += 1
    return k
assert tick(65) == 162
top = Counter(); drops = longest = 0; N = 1 << 14
for x0 in range(N):
    if x0 % 4 not in (1, 2): continue
    x = x0; seen = set(); best = 0; prev = 0
    while x not in seen:
        seen.add(x); d = depth(x); drops += d < prev; prev = d; best = max(best, d); x = tick(x)
    longest = max(longest, len(seen)); top[best] += 1
print(f"eligible starts below {N}: all repeat; longest orbit {longest}; times the depth fell along a tick: {drops}")
print("largest depth on the orbit: number of starts", dict(sorted(top.items())))
