import sys
sys.path.insert(0,'.')
from oel import d222tasks
from oel.examsearch import INTERMEDIATE,FAMILIES
def tick(r,x):
    q=0;o=0;j=0;n=x.bit_length()+2
    for j in range(n):
        q,e=r[2*q+(x>>j&1)]; o|=e<<j
    return o>>1
N=1<<14
print("code: worst growth of width over one tick | two ticks (F^2 vs x) ; worst growth of ones count")
for c in INTERMEDIATE+sum(FAMILIES,()):
    r=d222tasks.rows(c); F=[tick(r,x) for x in range(N)]
    w=max(F[x].bit_length()-x.bit_length() for x in range(1,N))
    w2=max(tick(r,F[x]).bit_length()-x.bit_length() for x in range(1,N))
    p=max(bin(F[x]).count('1')-bin(x).count('1') for x in range(1,N))
    print(c,w,w2,p,"zero->",F[0])
