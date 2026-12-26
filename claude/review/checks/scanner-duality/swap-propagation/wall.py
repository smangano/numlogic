"""Wall law: if row h+1 differs at tick l while rows h, h+1, h+2 agree at tick l-1, then row h differs at tick l.
Exhaustive over the cells involved, then on the 43 known cycles at every lag, then the consequences for the edges."""
from itertools import product
from common import *
f=lambda u1,w1,u0,w0: u1^(w1&(u0|w0))          # X[h+2](l-1) from X[h+1](l),X[h](l),X[h+1](l-1),X[h](l-1)
n=0
for u0,w0,u,w in product((0,1),repeat=4):       # track 1; track 2 has u flipped, w equal, tick l-1 equal
    assert f(u,w,u0,w0)!=f(1-u,w,u0,w0); n+=1
print("exhaustive cases",n)
E=lambda q,x:1494//6**(2*q+x)%6
def run(q,w):
    for x in w: q=E(q,x)>>1
    return q
print("00 merges all states:",len({run(q,(0,0)) for q in range(3)})==1)
used=0; longest=0
for name,x in load().items():
    r=orbit(x); p=len(r); H=max(z.bit_length() for z in r)+3
    for L in range(1,p):
        for t in range(p):
            a,b=r[t-1],r[(t-1+L)%p]; c,d=r[t],r[(t+L)%p]; A,B=a^b,c^d; k=0
            for h in range(H-3):
                if B>>(h+1)&1 and not (A>>h)&7:
                    assert B>>h&1; used+=1; k+=1; longest=max(longest,k)
                    assert (a>>h&3)!=0          # no 00 in the agreeing tick beside a wall
                else: k=0
print("uses on real cycles, all lags",used,"longest wall",longest,"rows; no exception")
