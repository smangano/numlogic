# prove.py - bounded-width certificates for drop-low-wire Mealy machines.
# Certificate (j,k,w0): for every finite input x, with y = F^j(x),
#     width(F^k(y)) <= max(width(y), w0).
# Then every orbit is bounded, hence enters a cycle.
import sys
from show import dec
def certify(T,n,j,k,w0):
    L=j+k
    def feed(s,t,b):
        # returns new state tuple, y-bit (or None), final bit (or None)
        s=list(s); yb=b if j==0 else None; fb=None; cur=b
        for m in range(L):
            if t<m: break
            q,o=T[s[m],cur]; s[m]=q
            if t==m: break          # first bit consumed by this layer: output dropped
            cur=o
            if m==j-1: yb=cur
            if m==L-1: fb=cur
        return tuple(s),yb,fb
    TC=L+w0+1
    # G: full-activity states from which some finite continuation keeps y silent forever
    from itertools import product
    allS=list(product(range(n),repeat=L))
    def zsilent(s):
        seen=set()
        while s not in seen:
            seen.add(s); s,yb,_=feed(s,TC,0)
            if yb: return False
        return True
    G={s for s in allS if zsilent(s)}
    ch=True
    while ch:
        ch=False
        for s in allS:
            if s in G: continue
            for b in (0,1):
                s2,yb,_=feed(s,TC,b)
                if not yb and s2 in G: G.add(s); ch=True; break
    start=((0,)*L,0,k+1); seen={start}; st=[start]
    while st:
        s,t,c=st.pop()
        for b in (0,1):
            s2,yb,fb=feed(s,t,b)
            c2=0 if yb else min(c+1,k+1)
            if fb and t-L>=w0 and c2>k and s2 in G: return False
            nd=(s2,min(t+1,TC),c2)
            if nd not in seen: seen.add(nd); st.append(nd)
    return True
def best(T,n,J,K,W):
    for L in range(1,J+K+1):
        for j in range(0,min(J,L-1)+1):
            k=L-j
            if k>K: continue
            for w0 in W:
                if certify(T,n,j,k,w0): return (j,k,w0)
    return None
if __name__=="__main__":
    n=int(sys.argv[1]); J=int(sys.argv[3]); K=int(sys.argv[4])
    from collections import Counter
    cnt=Counter()
    for line in open(sys.argv[2]):
        if not line.startswith("CONV"): continue
        code=int(line.split("code=")[1].split()[0])
        r=best(dec(code,n),n,J,K,(0,3,6))
        cnt[r is not None]+=1
        print(code, r, line.split()[-1], flush=True)
    print(cnt,file=sys.stderr)
