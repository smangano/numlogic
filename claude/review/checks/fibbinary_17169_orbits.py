"""Orbits of 17169 in fibbinary coordinates, z -> H(3z) with H = F/3, for all fibbinary
starts below 2^16: distinct cycles reached and maximum climb above the start width.
Run from a checkout of codex/arithmetic-24; edit the /tmp/a24 path to that checkout."""
import sys
sys.path.insert(0, "/tmp/a24/claude/machines")
from show import dec, step
T = dec(17169, 3)
H = lambda z: step(T, 3, 3 * z) // 3
fib = lambda z: z & (z >> 1) == 0
cycles, gain = set(), {}
for z0 in range(1 << 16):
    if not fib(z0): continue
    seen, z, mw = set(), z0, z0.bit_length()
    while z not in seen:
        seen.add(z); z = H(z); mw = max(mw, z.bit_length())
    c, y = [z], H(z)
    while y != z: c.append(y); y = H(y)
    cycles.add(tuple(sorted(c)))
    w = z0.bit_length(); gain[w] = max(gain.get(w, 0), mw - w)
print("distinct cycles from fibbinary starts < 2^16:", [(len(c), c) for c in cycles])
print("max extra width over the start, by start width:", gain)
