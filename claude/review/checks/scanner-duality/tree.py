"""Boundary extensions of a known cycle for EVERY width at once, one period p at a time.

Position k carries the entering state s_k(t) and the bit x_k(t), t mod p.  The table gives
   s_{k+1}(t) = next(s_k(t), x_k(t)),   x_{k-1}(t+1) = out(s_k(t), x_k(t)).
Going down from a cut in state A, x_k is known and s_k(t) is any predecessor of s_{k+1}(t)
under x_k(t).  A layer with s_k = A at all t is a complete number with this cut.
Usage: tree.py code seed p [node limit]
"""
import sys, itertools
from collections import Counter
def table(c): return [[divmod(c//6**(2*q+b)%6,2) for b in (0,1)] for q in range(3)]
def scan(T,x):
    q=out=i=0
    while x or any(T[r][0][1] for r in reach(T,q)):
        q,o=T[q][x&1]; out|=o<<i; x>>=1; i+=1
    return out
def reach(T,q):
    s=[]
    while q not in s: s.append(q); q=T[q][0][0]
    return s
def run(code,seed,p,limit=10**7):
    T=table(code)
    pred=[[[q for q in range(3) if T[q][b][0]==s] for b in (0,1)] for s in range(3)]
    C=[seed]
    while (y:=scan(T,C[-1])>>1)!=seed: C.append(y)
    assert p%len(C)==0
    top=[C[t%len(C)] for t in range(p)]
    low=tuple(scan(T,h)&1 for h in top)
    x=tuple(low[(t-1)%p] for t in range(p))      # x_{j-1}(t) = low output of the high part one tick before
    layer=[((0,)*p,x,tuple(top))]; nodes=1; depth=0; found=[]; sizes=[1]; widest=0
    while layer and nodes<limit:
        depth+=1; new=[]
        for s,x,val in layer:
            opts=[pred[s[t]][x[t]] for t in range(p)]
            if not all(opts): continue
            v2=tuple(2*val[t]+x[t] for t in range(p))
            for r in itertools.product(*opts):
                y=tuple(T[r[t-1]][x[t-1]][1] for t in range(p))
                new.append((r,y,v2))
                if not any(r):
                    for t in range(p): assert scan(T,v2[t])>>1==v2[(t+1)%p]
                    q=next(d for d in range(1,p+1) if v2[d%p:]+v2[:d%p]==v2)
                    found.append((depth,q,min(v2)))
            if nodes+len(new)>limit: break
        nodes+=len(new); layer=new; sizes.append(len(new))
    return sorted(set(found)),nodes,depth,not layer,sizes
if __name__=='__main__':
    a=list(map(int,sys.argv[1:]))
    f,n,d,done,sizes=run(*a)
    print(a,'COMPLETE' if done else 'cut off','layers',d,'nodes',n,'found',f,'sizes',sizes[:60],flush=True)
