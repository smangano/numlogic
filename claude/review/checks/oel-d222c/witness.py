"""Check block.cpp's witnesses by direct iteration: m consecutive values fit in n bits, the next does not, n >= m.
A witness at depth 32 refutes the block rule at every depth 1..32 (start later in the same run)."""
import re, sys
def tick(c, x):
    r = [((c//6**i % 6)//2, (c//6**i % 6) % 2) for i in range(6)]; q = y = 0
    for j in range(x.bit_length() + 2):
        q, o = r[2*q + (x >> j & 1)]; y |= o << j
    return y >> 1
for line in sys.stdin:
    g = re.match(r"witness (\d+) (\d+) 0 low=(\d+) high=([01]*)", line)
    if not g: continue
    c, m, low = map(int, g.groups()[:3]); n = m + len(g[4]); x = low
    for k, b in enumerate(g[4]): x |= int(b) << (m + k)
    v = [x]
    for _ in range(m): v.append(tick(c, v[-1]))
    ok = all(y < 1 << n for y in v[:m]) and v[m] >= 1 << n and n >= m
    print(c, "depth", m, "capacity", n, "input", x, "confirmed" if ok else "WRONG")
