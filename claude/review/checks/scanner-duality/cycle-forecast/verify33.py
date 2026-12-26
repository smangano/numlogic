"""Rebuild the 33-tick cycle of 1494 from its parity word and check it with the plain base-six scan."""
import sys; sys.path.insert(0,__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','swap-propagation'))
from common import step,orbit,load
def build(word,p):
    X=[[0]*p,[0]*p]
    X[1]=[word>>t&1 for t in range(p)]; X[0]=[X[1][(t-1)%p] for t in range(p)]     # row -1 at t+1 = row 0 at t
    while any(X[-1]) or any(X[-2]):
        w,u=X[-2],X[-1]; X.append([u[(t+1)%p]^(w[(t+1)%p]&(u[t]|w[t])) for t in range(p)]); assert len(X)<5000
    rows=X[1:]; return [sum(r[t]<<h for h,r in enumerate(rows)) for t in range(p)]
c=build(0xed09989c,33); x=min(c); r=orbit(x)
print("period",len(r),"minimum",hex(x),"widths",min(z.bit_length() for z in r),"to",max(z.bit_length() for z in r))
print("replay:",all(step(c[t])==c[(t+1)%33] for t in range(33)),"distinct",len(set(c)))
W=orbit(load()["P05"]) if "P05" in load() else []
best=0
for n,y in load().items():
    for a in orbit(y):
        for b in r:
            A,B=bin(a)[2:],bin(b)[2:]; k=0
            while k<min(len(A),len(B)) and A[k]==B[k]: k+=1
            if k>best: best,who=k,n
print("longest common top with a known cycle:",best,"bits,",who)
