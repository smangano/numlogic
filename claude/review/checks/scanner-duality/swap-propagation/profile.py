"""Profile h(t) = highest row where tick t and tick t+L differ, for the 43 known cycles and every lag L (standard library).
Lap: the difference has period g (g = L if the period is 2L, else the full period).
Checks: drop h(t)-h(t+1) < 2g+3 and spread max h - min h <= (g-1)(g+5)."""
from common import *
from collections import defaultdict
half=defaultdict(list); worst=(0,);ws=(0,);n=0
def prof(r,L):
    p=len(r); return [(r[t]^r[(t+L)%p]).bit_length()-1 for t in range(p)]
for name,x in load().items():
    r=orbit(x); p=len(r)
    for L in range(1,p):
        h=prof(r,L); g=L if 2*L==p else p
        assert min(h)>=0
        R=max(h[t]-h[(t+1)%p] for t in range(p)); F=max(h[(t+1)%p]-h[t] for t in range(p)); S=max(h)-min(h); n+=1
        assert R<2*g+3 and S<=(g-1)*(g+5),(name,L,R,S)
        worst=max(worst,(R/g,name,L,R,g)); ws=max(ws,(S/g,name,L,S,g))
        if 2*L==p: half[g].append((S,R,F,min(h),max(h),name))
print("cycles and lags checked:",n,"; no violation. Largest drop per lap tick:",worst,"; largest spread per lap tick:",ws)
for g,v in sorted(half.items()):
    S=[a[0] for a in v]
    print("half-period lap",g,":",len(v),"cycles; spread",min(S),"to",max(S),"| largest drop to the right",max(a[1] for a in v),"| largest drop to the left",max(a[2] for a in v),"| rows left below the lowest tick",min(a[3] for a in v),"to",max(a[3] for a in v),"| bounds: drop",2*g+2,"spread",(g-1)*(g+5))
r=orbit(load()["D"]); print("D, lag 24:",prof(r,24)[:24])
# after the lap closes: how different are the two tracks, compared with two unrelated bits of the same density?
tot=0;exp=0.0;low=defaultdict(list)
for name,x in load().items():
    r=orbit(x); p=len(r); L=p//2; m=min(prof(r,L))
    for h in range(m):
        f=sum((r[t]>>h^r[t+L]>>h)&1 for t in range(L)); d=sum(z>>h&1 for z in r)/p
        tot+=f; exp+=L*2*d*(1-d); low[L].append(f)
print("below closure: flips",tot,"unrelated bits would give",round(exp),"ratio %.3f"%(tot/exp),"; fewest flips in a row, by lap:",{k:min(v) for k,v in low.items()},"; rows",{k:len(v) for k,v in low.items()})
