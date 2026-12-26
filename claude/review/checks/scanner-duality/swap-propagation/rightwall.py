"""Why a disagreement cannot stand still. Checks of every step (standard library; the last part needs python-sat)."""
from itertools import product
from common import *
E=lambda q,x:1494//6**(2*q+x)%6
inv={(q,E(q,x)&1):(x,E(q,x)>>1) for q in range(3) for x in (0,1)}   # (state, emission) -> (input, next state)
print("backward table, state/emission -> input/next:",{("ABC"[q],e):(x,"ABC"[n]) for (q,e),(x,n) in sorted(inv.items())})
assert all(inv[q,0][1]==0 for q in range(3))                         # emission 0 sends every state to A
assert [inv[q,1][1] for q in range(3)]==[1,2,0] and [inv[q,1][0] for q in range(3)]==[1,0,0]
def back(e,q):                                                        # inputs from emissions, bottom to top
    x=[]
    for z in e: a,q=inv[q,z]; x.append(a)
    return x
# tick r = 1,0,0 repeating; earlier ticks are forced after a zero. Row h of tick t uses emission = row h-1 of tick t+1.
for ph in range(3):
    row=[[1,0,0][(h+ph)%3] for h in range(400)]                       # tick r, rows 1..400
    z=next(h for h in range(400) if row[h]==0 and row[h+1]==1); prev=z
    for j in range(1,60):
        cand=[back(row,q) for q in range(3)]                          # x[i] is row i+1 relative to row's index
        cand=[[None]+c for c in cand]
        lo=prev+2; assert all(c[lo:]==cand[0][lo:] for c in cand)     # forced from two rows above the zero
        new=cand[0][:400]; pat=new[lo:lo+3]; assert pat==([1,1,0] if j==1 else [1,0,1])
        assert all(new[h]==new[h+3] for h in range(lo,390))
        nz=next(h for h in range(lo,400) if new[h]==0); assert nz==prev+(4 if j==1 else 3); prev=nz
        row=[0 if v is None else v for v in new]
print("ticks before the edge: forced period-3 rows, zero moves up 4 rows, then 3 per tick, for 59 ticks and all phases")
# real cycles, all lags: while tick t+1 agrees, below a flip at tick t the bits of t+1 are all 1
used=0; longest=0
for name,x in load().items():
    r=orbit(x); p=len(r); H=max(z.bit_length() for z in r)+3
    for L in range(1,p):
        for t in range(p):
            D=r[t]^r[(t+L)%p]; N=r[(t+1)%p]; G=N^r[(t+1+L)%p]
            for h in range(1,H):
                if D>>h&1 and not G>>(h-1)&1 :          # flip at row h, next tick agrees in row h-1
                    k=h-2; n=0
                    while k>=0 and not G>>k&1 and not G>>(h-1)&1 : 
                        assert N>>k&1, (name,L,t,h,k); used+=1; n+=1; k-=1
                    longest=max(longest,n)
print("rows of ones beside a right edge on real cycles, all lags:",used,"longest",longest,"; no exception")
