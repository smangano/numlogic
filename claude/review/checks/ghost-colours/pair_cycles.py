#!/usr/bin/env python3
# Cycles and entry times of 13815 and 40374 for every seed below 2^BITS.  Finite data, no proof.
# usage: pair_cycles.py [BITS=16]        (a few seconds at 16, under a minute at 18)
import sys, collections
BITS = int(sys.argv[1]) if len(sys.argv) > 1 else 16
NEXT = [[1, 2], [2, 1], [2, 0]]; OUT = [[1, 0], [1, 1], [0, 1]]      # states A, B, C = 0, 1, 2
def F(x, start):
    s = start; y = 0; i = 0
    while x >> i or s != 2 or i < 2:
        b = (x >> i) & 1; o = OUT[s][b]; s = NEXT[s][b]
        if i: y |= o << (i - 1)
        i += 1
    return y
for code, start in ((13815, 0), (40374, 2)):
    periods = collections.Counter(); late = (-99, 0, 0); cyc = {}
    for x in range(1 << BITS):
        seen = {}; y = x; t = 0
        while y not in seen:
            seen[y] = t; y = F(y, start); t += 1
        entry = seen[y]; els = [z for z, tt in seen.items() if tt >= entry]
        periods[t - entry] += 1; cyc[min(els)] = (t - entry, max(z.bit_length() for z in els))
        if entry - x.bit_length() > late[0]: late = (entry - x.bit_length(), x, entry)
    print(f'{code}: every seed below 2^{BITS}: seeds by period {dict(sorted(periods.items()))}; the latest entry is at tick width + '
          f'{late[0]} (seed {late[1]}, tick {late[2]}); {len(cyc)} cycles reached')
    print('   (least element, period, widest element):', sorted((k,) + v for k, v in cyc.items()))
