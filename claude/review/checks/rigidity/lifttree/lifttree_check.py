"""Second implementation of lifttree.cpp (sets of rows only, Python integers, base-six table) for the tick limits that die out."""
import sys
T=[1494//6**j%6 for j in range(6)]
def g(q,y):
    o=i=0
    while y or q: e=T[2*q+(y&1)]; o|=(e&1)<<i; i+=1; q=e>>1; y>>=1
    return o>>1
for D in map(int,sys.argv[1:]):
    S={1}; lvl=0; hist=[]
    while S:
        cur=S; nxt=set(); w=lvl+1
        for t in range(D):
            nw=set()
            for y in cur:
                for q in (0,1):
                    z=g(q,y); (nxt if z.bit_length()>w else nw).add(z)
            cur=nw
        lvl+=1; hist.append(len(nxt)); S=nxt
        if lvl>80: break
    print(f"D {D}: extinct at level {lvl}" if not S else f"D {D}: alive at level {lvl}", "| rows at levels 33, 41, 43:", [hist[i-1] if i<=len(hist) else None for i in (33,41,43)], "| largest level size", max(hist))
