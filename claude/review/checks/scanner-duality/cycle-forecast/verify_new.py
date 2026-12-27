"""Rebuild the 33- and 39-tick cycles of 1494 from their parity words and check them with the plain base-six scan."""
import sys; sys.path.insert(0,__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','swap-propagation'))
from common import step,orbit,load
def build(word,p):
    X=[[0]*p,[0]*p]
    X[1]=[word>>t&1 for t in range(p)]; X[0]=[X[1][(t-1)%p] for t in range(p)]     # row -1 at t+1 = row 0 at t
    while any(X[-1]) or any(X[-2]):
        w,u=X[-2],X[-1]; X.append([u[(t+1)%p]^(w[(t+1)%p]&(u[t]|w[t])) for t in range(p)]); assert len(X)<5000
    rows=X[1:]; return [sum(r[t]<<h for h,r in enumerate(rows)) for t in range(p)]
known={n:orbit(y) for n,y in load().items()}
for word,p in ((0xed09989c,33),(0x11acccd59f,39)):
    c=build(word,p); x=min(c); r=orbit(x)
    assert len(r)==p==len(set(c)) and all(step(c[t])==c[(t+1)%p] for t in range(p))
    best=(0,"")
    for n,o in known.items():
        for a in o:
            for b in r:
                A,B=bin(a)[2:],bin(b)[2:]; k=0
                while k<min(len(A),len(B)) and A[k]==B[k]: k+=1
                best=max(best,(k,n))
    print("period",p,"least element",hex(x),"widths",min(z.bit_length() for z in r),"to",max(z.bit_length() for z in r),"| longest common top with a listed cycle:",best)
