"""Families of the known cycles of 1494 (Section 8 of notes/1494-structure.md).

Reads cycle lists written by `./ring P 4096 list` or `./basin P 100000 list` and reports
  - the move word (G = one bit wider, S = two bits narrower) of every cycle, up to rotation,
  - how many top bits the rows of the cycles of one family share,
  - whether any cycle is literally the top of another on every tick (expect: none).
Usage: python3 -B families.py r12.txt r18.txt r21.txt r24.txt
"""
import sys
from collections import Counter, defaultdict
from ringlib import load

def moves(r):
    p = len(r); return ''.join('G' if r[(i + 1) % p].bit_length() > r[i].bit_length() else 'S' for i in range(p))
def prim(w):
    n = len(w)
    return next(w[:d] for d in range(1, n + 1) if n % d == 0 and w[:d] * (n // d) == w)
def canon(w):
    return min(w[i:] + w[:i] for i in range(len(w)))
def tb(x): return bin(x)[2:]

cyc = {}
for fn in sys.argv[1:]:
    for r in load(fn):
        if len(r) > 1: cyc[min(r)] = r
fam = defaultdict(list)
for k, r in cyc.items(): fam[canon(prim(moves(r)))].append(r)
print(len(cyc), "cycles,", len(fam), "move words")
for w, rs in sorted(fam.items(), key=lambda kv: (len(kv[0]), kv[0])):
    per = Counter(len(r) for r in rs)
    wid = sorted(max(x.bit_length() for x in r) for r in rs)
    # rows of the family at the phase where the moves read w; common top of all of them
    rows = []
    for r in rs:
        m = moves(r); p = len(r)
        for s in range(p):
            if (m[s:] + m[:s]).startswith(w): rows.append(tb(r[s]))
    common = 0
    while all(len(x) > common for x in rows) and len({x[common] for x in rows}) == 1: common += 1
    print(f"  {w:24s} cycles by period {dict(sorted(per.items()))}  largest widths {wid[0]}..{wid[-1]}  "
          f"top bits shared by all {len(rows)} rows at that phase: {common}")
stacked = 0
items = list(cyc.values())
for r1 in items:
    for r2 in items:
        p1, p2 = len(r1), len(r2)
        if r1 is r2 or p2 % p1 or max(map(int.bit_length, r1)) >= max(map(int.bit_length, r2)): continue
        if any(all(tb(r2[t]).startswith(tb(r1[(t + s) % p1])) for t in range(p2)) for s in range(p1)): stacked += 1
print("pairs where every row of one cycle is exactly the top of the matching row of another:", stacked)
