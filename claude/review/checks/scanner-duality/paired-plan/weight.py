"""Is there a window weight on disagreements that never decreases going down one column?
Uses sampled cyclic pairs only: 'infeasible' is a proof of no-go (exactness: re-check the dual), 'feasible' is not a proof."""
import random,sys,numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
E=lambda q,x:1494//6**(2*q+x)%6
INV={(q,E(q,x)&1):x for q in range(3) for x in (0,1)}
def up(c):
    n=len(c); return [(E(*c[t])>>1,INV[E(*c[t])>>1,c[(t+1)%n][1]]) for t in range(n)]
code=lambda u:2*u[0]+u[1]
def feats(a,b,w):
    n=len(a); d={}
    for t in range(n):
        A=tuple(code(a[(t+i)%n]) for i in range(w)); B=tuple(code(b[(t+i)%n]) for i in range(w))
        if A!=B:
            k=min((A,B),(B,A)); d[k]=d.get(k,0)+1
    return d
DEPTH=2
def run(w,sign,seed=1,N=1500):
    R=random.Random(seed); rows=set()
    for _ in range(N):
        n=R.choice([2,3,4,5,6,8,10,12]); free=R.random()<.5
        a=[(R.randrange(3) if free else 0,R.getrandbits(1)) for _ in range(n)]
        if R.random()<.5: b=[(R.randrange(3) if free else 0,R.getrandbits(1)) for _ in range(n)]
        else:
            b=list(a); i=R.randrange(n); b[i]=(b[i][0],1-b[i][1])
        for h in range(25):
            ua,ub=up(a),up(b); d=feats(a,b,w)
            if not d: break
            if h>=DEPTH:
                e=feats(ua,ub,w); r={k:d.get(k,0)-e.get(k,0) for k in set(d)|set(e)}
                rows.add(tuple(sorted((k,v) for k,v in r.items() if v)))
            a,b=ua,ub
    rows=[r for r in rows if r]; idx={}
    for r in rows:
        for k,_ in r: idx.setdefault(k,len(idx))
    I=[];J=[];V=[]
    for i,r in enumerate(rows):
        for k,v in r: I.append(i);J.append(idx[k]);V.append(-sign*v)
    A=csr_matrix((V,(I,J)),shape=(len(rows),len(idx)))
    # maximise total strict change over all rows, weights in [-1,1]: optimum 0 means only trivial (conserved) weights
    s=np.asarray(A.sum(axis=0)).ravel()
    res=linprog(s,A_ub=A,b_ub=np.zeros(len(rows)),bounds=[(-1,1)]*len(idx),method='highs')
    print('window',w,'weight grows going','down' if sign>0 else 'up','| constraints',len(rows),'unknowns',len(idx),'| best total growth',round(-res.fun,6),flush=True)
DEPTH=int(sys.argv[1]); run(int(sys.argv[2]),int(sys.argv[3]),N=int(sys.argv[4]))
