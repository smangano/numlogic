"""Is the top of the period-12 cycle of 0x2c51ad79ef1bf331b4d6ca2f8b self-sustaining?

Replace the low part of its least row and count how long the top 80 bits of the orbit
keep following the rows of the cycle.  If the top did not care what lies below, every
low part would give a bounded orbit and hence a cycle with this top.

    python3 -B top_autonomy.py        (about 10 s)
"""
import collections, random
from scan import F

C0 = 0x2c51ad79ef1bf331b4d6ca2f8b
C = [C0]
for _ in range(11):
    C.append(F(C[-1]))
assert F(C[-1]) == C0

def top(x, k):
    return x >> (x.bit_length() - k)

def follows(x, ticks, k=80):
    for t in range(ticks):
        if x.bit_length() < k or top(x, k) != top(C[t % 12], k):
            return t
        x = F(x)
    return ticks

def cycle_of(x):
    seen = {}
    t = 0
    while x not in seen:
        seen[x] = t
        x = F(x)
        t += 1
    p = t - seen[x]
    m = x
    for _ in range(p):
        x = F(x)
        m = min(m, x)
    return p, m

T = 3000
keep = [low for low in range(256) if follows((C0 >> 8 << 8) | low, T) == T]
print(f"low 8 bits replaced by each of 256 values: the top survives {T} ticks for {len(keep)} of them")
ends = collections.Counter(cycle_of((C0 >> 8 << 8) | low) for low in keep)
for (p, m), n in ends.items():
    print(f"   {n} of these end on the cycle of period {p} through {m:#x}")

random.seed(1)
for d in (4, 8, 16, 32, 64, 128):
    B = d + 8
    lengths = [follows(((C0 >> 8) << B) | random.getrandbits(B), T) for _ in range(300)]
    print(f"low part of {B:3d} random bits under the same top, 300 trials: "
          f"survives {T} ticks {sum(1 for f in lengths if f == T)} times, longest survival otherwise {max(f for f in lengths if f < T)} ticks")
