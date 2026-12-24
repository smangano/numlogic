#!/usr/bin/env python3
# How far do the two prices sit above the true orbit widths?  Every seed below 2^BITS, plain Python, from the two
# wdfa_*.json files and the scanner table.  Also re-checks P(F(y)) <= P(y) at every point of every orbit visited.
# usage: price_sharpness.py [BITS=16]        (about 10 seconds at 16)
import json, os, sys
BITS = int(sys.argv[1]) if len(sys.argv) > 1 else 16
HERE = os.path.dirname(os.path.abspath(__file__))
NEXT = [[1, 2], [2, 1], [2, 0]]; OUT = [[1, 0], [1, 1], [0, 1]]      # states A, B, C = 0, 1, 2
for code, start, scale in ((40374, 2, 1), (13815, 0, 2)):
    w = json.load(open(os.path.join(HERE, f'wdfa_{code}.json'))); n = w['n']; dfa = w['dfa']; sol = w['sol']
    def F(x):                                 # one tick: scan, flush on zeros until the scanner rests in C, drop the first output
        s = start; y = 0; i = 0
        while x >> i or s != 2 or i < 2:
            b = (x >> i) & 1; o = OUT[s][b]; s = NEXT[s][b]
            if i: y |= o << (i - 1)
            i += 1
        return y
    def P(x):
        s = 0; t = 0
        while x:
            b = x & 1; t += sol[2 * s + b]; s = dfa[2 * s + b]; x >>= 1
        return t + sol[2 * n + s]
    rise = (0, 0); slack = (0, 0); viol = 0
    for x in range(1, 1 << BITS):
        seen = set(); y = x; widest = 0
        while y not in seen:
            seen.add(y); widest = max(widest, y.bit_length()); z = F(y)
            if P(z) > P(y): viol += 1
            y = z
        if widest - x.bit_length() > rise[0]: rise = (widest - x.bit_length(), x)
        if P(x) // scale - widest > slack[0]: slack = (P(x) // scale - widest, x)
    print(f'{code}: every seed below 2^{BITS}: the price rises on {viol} orbit steps; the width rises above the seed width by at most '
          f'{rise[0]} (seed {rise[1]}); the width bound P/{scale} exceeds the widest tape of the orbit by at most {slack[0]} '
          f'(seed {slack[1]}, P = {P(slack[1])})')
