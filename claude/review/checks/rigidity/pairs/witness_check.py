"""Replays the paths of witness.cpp with the base-six table. Usage: witness_check.py N k B file"""
import sys
N, k, B = map(int, sys.argv[1:4]); m = (1 << k) - 1
def F(x):
    o = q = i = 0
    while x or q: e = 1494 // 6 ** (2 * q + (x & 1)) % 6; o |= (e & 1) << i; i += 1; q = e >> 1; x >>= 1
    return o >> 1
good = 0; out = []
for l in open(sys.argv[4]):
    t = l.split(); a, b = int(t[0]), int(t[1])
    if t[2] == 'none': out.append((a, b, 'none')); continue
    c = list(map(int, t[2:])); ex = ti = 0; ok = c[0] < 1 << N and c[-1].bit_length() > B
    for u, v in zip(c, c[1:]):
        if F(u) == v: ti += 1
        elif {u & m, v & m} == {a, b} and u >> k == v >> k: ex += 1
        else: ok = False
    good += ok; out.append((a, b, 'ok' if ok else 'BAD', c[0], ti, ex))
print(f"cut {k}: {good} of {len(out)} paths valid; (a, b, ok, seed, ticks, exchanges):", out[:15])
