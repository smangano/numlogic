"""Births in the 43 known cycles: compare each cycle with itself half a period later, highest differing row first."""
from common import *
shapes={}
for name,x in load().items():
    r=orbit(x); p=len(r); L=p//2; H=max(z.bit_length() for z in r)+3
    X=[[z>>h&1 for z in r] for h in range(H)]
    fl=[[t for t in range(p) if X[h][t]!=X[h][(t+L)%p]] for h in range(H)]
    top=max(h for h in range(H) if fl[h]); w=X[top-1]
    for t in fl[top]:
        a,b=(t,(t+L)%p) if X[top][t] else ((t+L)%p,t)      # a: the track carrying 1
        assert w[a]&w[a-1]==1 and w[b]&w[b-1]==0            # the lemma
        assert X[top+1][a-1]==0 and X[top][a-1]==0
    n=[len(f)//2 for f in fl]
    shapes.setdefault((p,tuple(n[top::-1][:8])),[]).append(name)
for (p,n),v in shapes.items(): print("period",p,"flips per half period, going down",n,":",len(v),"cycles",v[0],"..",v[-1])
