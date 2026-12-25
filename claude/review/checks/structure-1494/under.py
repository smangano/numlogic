"""For each cycle, which shorter cycle does it sit under?  Rows are compared from the top bit down.
Usage: python3 under.py LISTFILE [LISTFILE ...]   (files written by ./ring P CAP list)"""
import sys
from scan import F
from ringlib import rebuild, rows, load
def shared(a,b):
    sa=bin(a)[2:]; sb=bin(b)[2:]; k=0
    while k<min(len(sa),len(sb)) and sa[k]==sb[k]: k+=1
    return k
cycles={}
for fn in sys.argv[1:]:
    for r in load(fn):
        key=min(r)
        cycles[key]=r
allc=sorted(cycles.values(),key=lambda r:(len(r),max(z.bit_length() for z in r)))
for R in allc:
    p=len(R); best=None
    for Q in allc:
        q=len(Q)
        if q>=p or p%q or max(z.bit_length() for z in Q)<16: continue   # too short to compare
        if max(z.bit_length() for z in Q)>=max(z.bit_length() for z in R): continue
        for ph in range(q):
            sh=[shared(R[t],Q[(t+ph)%q]) for t in range(p)]
            miss=max(Q[(t+ph)%q].bit_length()-sh[t] for t in range(p))
            if best is None or min(sh)>best[0]: best=(min(sh),miss,q,min(Q),max(z.bit_length() for z in Q))
    w=max(z.bit_length() for z in R)
    if best: print(f"period {p:2d} width {w:3d}: every row shares its top {best[0]:3d} bits or more with the period {best[2]} cycle of {best[3]:#x} (width {best[4]}); at worst the bottom {best[1]} bits of a short row differ")
    else: print(f"period {p:2d} width {w:3d}: no cycle of at least 16 bits with a period dividing it")
