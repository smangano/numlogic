"""How the block transducer of 14247 acts on the five periodic patterns.

Units: a = 0 and the four five-cell words cb, bba, caa, bc (11110, 10100,
11100, 10111).  Entered in the aligned state S each unit maps to the next
and leaves S.  Entered in P or H (a defect coming from below) the table
printed here says what comes out and in which state the head leaves.
"""
import sys
sys.path.insert(0, __file__.rsplit('/claude/', 1)[0])
from parts_14247 import HEAD, bits
UNITS = ['a', 'cb', 'bba', 'caa', 'bc']
def run(q, w):
    out = ''
    for x in w:
        for s, i, o, s2 in HEAD:
            if s == q and i == x: out += o; q = s2; break
    return out, q
print('state unit -> output state   cells in/out')
for q in 'SPH':
    for u in UNITS:
        o, q2 = run(q, u)
        print(f'  {q}   {u:4s} -> {o or "-":4s} {q2}      {len(bits(u))}/{len(bits(o))}')
