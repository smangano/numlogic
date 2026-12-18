# grow.py - uniform growth certificate: for some k, every finite input x of width >= k+1
# has width(F^k x) > width(x).  Then every such orbit is unbounded.  Finite check on the
# reachable states of a stack of k copies of the table.
import sys
from show import dec
def uniform_growth(T,n,k):
    def feed(s,t,b):
        s=list(s); cur=b; fb=None
        for m in range(k):
            if t<m: break
            q,o=T[s[m],cur]; s[m]=q
            if t==m: break
            cur=o
            if m==k-1: fb=cur
        return tuple(s),fb
    start=((0,)*k,0); seen={start}; st=[start]
    while st:
        s,t=st.pop()
        for b in (0,1):
            s2,_=feed(s,t,b); nd=(s2,min(t+1,k))
            if nd not in seen: seen.add(nd); st.append(nd)
        if t<k: continue                 # only inputs whose top wire is at position >= k
        s2,_=feed(s,k,1)
        for _ in range(k): s2,_=feed(s2,k,0)
        vis=set(); hit=False
        while s2 not in vis:
            vis.add(s2); s2,fb=feed(s2,k,0)
            if fb: hit=True; break
        if not hit: return False
    return True
if __name__=="__main__":
    n=int(sys.argv[1]); K=int(sys.argv[3]); got=tot=0
    for line in open(sys.argv[2]):
        p=line.split()
        if p[2]!='None': continue
        code=int(p[0]); T=dec(code,n); tot+=1
        r=next((k for k in range(1,K+1) if uniform_growth(T,n,k)),None); got+= r is not None
        print(code,r,flush=True)
    print("uniform growth certified",got,"of",tot,file=sys.stderr)
