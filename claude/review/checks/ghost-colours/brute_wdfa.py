#!/usr/bin/env python3
# Brute force for a priced automaton: P(F(x)) <= P(x) for every x below 2^BITS.
# It uses the JSON file and the scanner table only: no product graph, and no code shared with cert_check.py, dlp.py or
# claude/automata/check_wdfa.py (the lab's decoder show.py is used once, to confirm the table on random inputs).
# usage: brute_wdfa.py WDFA.json [BITS=24]
import sys, json, random
import numpy as np
w = json.load(open(sys.argv[1])); BITS = int(sys.argv[2]) if len(sys.argv) > 2 else 24
n = w['n']; dfa = np.array(w['dfa'], dtype=np.int32)
price = np.array(w['sol'][:2 * n], dtype=np.int32); end = np.array(w['sol'][2 * n:], dtype=np.int32)
assert len(w['sol']) == 3 * n and price.min() >= 1 and end.min() >= 0
# The scanner in the labelling of 13815: states A, B, C = 0, 1, 2.  13815 starts each tick in A, 40374 in C.
NEXT = np.array([[1, 2], [2, 1], [2, 0]], dtype=np.int8)    # NEXT[state][bit read]
OUT = np.array([[1, 0], [1, 1], [0, 1]], dtype=np.int8)     # OUT[state][bit read]
START = {13815: 0, 40374: 2}[w['code']]
one = np.uint64(1)
def F(x):                                                   # one tick; the first output is dropped
    s = np.full(x.shape, START, dtype=np.int8); y = np.zeros_like(x)
    for i in range(BITS + 3):
        b = ((x >> np.uint64(i)) & one).astype(np.int8)
        o = OUT[s, b]; s = NEXT[s, b]
        if i: y |= o.astype(np.uint64) << np.uint64(i - 1)
    return y
def P(x):                                                   # prices along the bits up to the top one, plus the end charge
    s = np.zeros(x.shape, dtype=np.int32); tot = np.zeros(x.shape, dtype=np.int32)
    for i in range(BITS + 3):
        rest = x >> np.uint64(i); inside = rest != 0
        idx = 2 * s + (rest & one).astype(np.int32)
        tot += np.where(inside, price[idx], 0); s = np.where(inside, dfa[idx], s)
    return tot + end[s]
sys.path.insert(0, '../../../machines')
from show import dec, step
T = dec(w['code'], 3); random.seed(7); xs = [random.randrange(1 << BITS) for _ in range(20000)] + list(range(4096))
assert F(np.array(xs, dtype=np.uint64)).tolist() == [step(T, 3, x) for x in xs], 'table differs from the machine code'
CH = 1 << 21; worst = None; drops = 0; widest = 0
for lo in range(0, 1 << BITS, CH):
    x = np.arange(lo, min(lo + CH, 1 << BITS), dtype=np.uint64); y = F(x); d = P(y) - P(x)
    m = int(d.max()); worst = m if worst is None else max(worst, m); drops += int((d < 0).sum())
    if m > 0: print('COUNTEREXAMPLE x =', int(x[int(d.argmax())])); sys.exit(1)
print(f"{sys.argv[1]}: machine {w['code']}, {n} states: P(F(x)) <= P(x) for every x below 2^{BITS} "
      f"({1 << BITS} inputs; largest P(F(x)) - P(x) is {worst}; it is negative on {drops} inputs); table confirmed on {len(xs)} inputs")
