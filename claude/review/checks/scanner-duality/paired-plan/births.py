"""Exact columns under B that repeat after P ticks, height by height (no table, no lost history).
A column is live if every B cell follows emission 1 and every C cell follows emission 0
(needed and sufficient for it to have a column below)."""
import sys,time
E=lambda q,x:1494//6**(2*q+x)%6
B=[2,1,2,5,1,3,1,0,0,0,0,1,2,1,2,0,1,3,1,0,0,0,0,1]
def preds(c):
    """All live columns one level down. c = tuple of codes 2q+e, cyclic."""
    n=len(c); opts=[]
    for t in range(n):
        x=c[t-1]&1; q2=c[t]>>1
        o=[2*q+(E(q,x)&1) for q in range(3) if E(q,x)>>1==q2]
        if not o: return []
        opts.append(o)
    ok=lambda a,b: b>>1==0 or (a&1)==(1 if b>>1==1 else 0)
    # backward feasibility for each first choice, then DFS
    out=[]
    for f in opts[0]:
        good=[None]*n
        good[n-1]={b for b in opts[n-1] if ok(b,f)}
        for t in range(n-2,-1,-1): good[t]={b for b in (opts[t] if t else [f]) if any(ok(b,z) for z in good[t+1])}
        if not good[0]: continue
        cur=[(f,)]
        for t in range(1,n): cur=[p+(b,) for p in cur for b in good[t] if ok(p[-1],b)]
        out+=[p for p in cur if ok(p[-1],p[0])]
    return out
P=int(sys.argv[1]); H=int(sys.argv[2]); F=[tuple(B*(P//24))]; t0=time.time(); allA=0
for h in range(1,H+1):
    G=[]
    for c in F: G+=preds(c)
    F=G; A=[c for c in F if all(v<2 for v in c)]
    new=[c for c in F if P==48 and c[:24]!=c[24:]]
    allA+=len(A)
    if h<=12 or h%12==0 or A or not F: print(h,'columns',len(F),'not 24-periodic',len(new),'all-A',len(A),flush=True)
    if not F or len(F)>300000 or time.time()-t0>75: print('stop at',h,len(F)); break
print('P',P,'completions',allA)
