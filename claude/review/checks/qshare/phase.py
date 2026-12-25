#!/usr/bin/env python3
"""Phase-free form of the two-period inequality for stays on Q (my own check).

Reads lines 'W n survivors s deaths T:count ...' written by qhist and prints, for each W,
  the largest share N(T+g)/N(T) over every tick T > W with N(T) > 0, for g = 18, 33 and 36 ticks,
  where N(T) = #{rule words of W letters with stay >= T},
  the same at the period starts T = 18j + 1 only (the convention of notes/1494-columns.md) for g = 18 and 36,
  and the two longest death ticks with the gap between them.
usage: python3 -B phase.py LOG [LOG ...]
"""
import sys
rows = []
for name in sys.argv[1:]:
    for line in open(name):
        f = line.split()
        if len(f) < 5 or f[0] != "W": continue
        W = int(f[1]); deaths = {int(a.split(":")[0]): int(a.split(":")[1]) for a in f[5:]}
        top = max(deaths); N = [0] * (top + 2)
        for T in range(top, -1, -1): N[T] = N[T + 1] + deaths.get(T, 0)
        get = lambda T: N[T] if T <= top else 0
        def best(gap, starts):
            return max(((get(T + gap) / get(T), T) for T in range(W + 1, top + 1) if get(T) and (not starts or T % 18 == 1)), default=(0.0, 0))
        late = sorted(T for T in deaths if T > W)
        rows.append((W, int(f[3]), best(18, False), best(33, False), best(36, False), best(18, True), best(36, True), late[-2] if len(late) > 1 else 0, top))
print(" W      words | any phase: 18 ticks    33 ticks    36 ticks | period starts: 18 ticks    36 ticks | two longest death ticks, gap")
for W, s, a18, a33, a36, p18, p36, second, top in sorted(rows):
    print(f"{W:2d} {s:10d} | {a18[0]:.3f} ({a18[1]:3d})  {a33[0]:.3f} ({a33[1]:3d})  {a36[0]:.3f} ({a36[1]:3d}) | {p18[0]:.3f} ({p18[1]:3d})  {p36[0]:.3f} ({p36[1]:3d}) | {second:3d} {top:3d}  {top - second:2d}")
