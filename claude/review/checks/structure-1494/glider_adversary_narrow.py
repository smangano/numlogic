"""Same question as adv_general.py for rows too narrow for the pure model: a row of width w, of which only the
top bit is known.  For ticks s < w-1 the scan enters the top bit's column in an arbitrary state; at tick w-1 the
low end has reached that column, so from then on the scan starts in state A at the lowest remaining column and
that column is dropped after the scan (the real tick)."""
import sys
def scan_from(bits, q):
    out=[]
    for b in bits:
        if q==0: o=b; q=1 if b else 0
        elif q==1: o=b^1; q=2 if o else 0
        else: o=b^1; q=0
        out.append(o)
    while q!=0:
        if q==1: out.append(1); q=2
        else: out.append(1); q=0
    return tuple(out)
def trim(o):
    o=list(o)
    while o and o[-1]==0: o.pop()
    return tuple(o)
pat=[2,2,-1,2]
T=70
worst=0
for w in range(1,60):
    for phase in range(4):
        # configuration: (offset of the lowest kept column above the original top column, bits)
        cur={(0,(1,))}
        last=0
        for s in range(T):
            d=pat[(s+phase)%4]
            nxt=set()
            for off,cfg in cur:
                top=off+len(cfg)-1          # absolute position of the top one, relative to the original top column
                if s<w-1:
                    for q in (0,1,2):
                        o=trim(scan_from(cfg,q))
                        if len(o)-1==top+d or (len(o)==0 and d==-1 and top==0): nxt.add((0,o))
                else:
                    # the low end is at column s-(w-1) above the original top column; cfg starts there
                    assert off==s-(w-1), (off,s,w)
                    o=trim(scan_from(cfg,0))
                    if off+len(o)-1==top+d and len(o)>=2: nxt.add((off+1,o[1:]))
            # at the tick where the low end arrives, re-anchor: nothing to do, offsets already agree
            cur=nxt
            if not cur: break
            last=s+1
        worst=max(worst,last)
    if w in (1,2,3,5,10,20,30,40,47,48,49,59): print("width",w,"longest window so far",worst,flush=True)
print("longest window over widths 1..59 and four phases:",worst)
