"""Which arrangements of swaps survive in the highest column c failing a shift?
Two tracks c, c' with equal inputs and equal upper column U(c). Standard library.
W(m): windows of c having m lower columns (free = any bottom states, A = all-A bottom)."""
from itertools import product
E=lambda q,x:1494//6**(2*q+x)%6
N={(q,x):E(q,x)>>1 for q in range(3) for x in (0,1)}
O={(q,x):E(q,x)&1 for q in range(3) for x in (0,1)}
# cell = (q,x) state and INPUT. U: state next(q,x), input = emission of cell t+1?? column rule below
def U(w):  # w cells (q,x); emission e; codes c=(q,e); next column (next(q,x), e'=x[t+1])
    out=[]
    for t in range(len(w)-1):
        q=N[w[t]]; e=w[t+1][1]
        x=[b for b in (0,1) if O[q,b]==e]      # emission determines the input
        out.append((q,x[0]))
    return tuple(out)
def runs(W,L):
    by={}
    for w in W:
        key=(tuple(x for q,x in w),tuple(N[c] for c in w))
        by.setdefault(key,[]).append(w)
    pats=set()
    for g in by.values():
        for a in g:
            for b in g:
                if a>=b: continue
                p=''.join('.' if u==v else ('a' if {u[0],v[0]}=={0,2} else 'b') for u,v in zip(a,b))
                pats.add(p)
    return pats
def maxruns(P):
    s=set()
    for p in P:
        for r in p.strip('.').split('.') if False else p.split('.'):
            pass
        # complete runs only: bounded by '.' on both sides
        i=0
        while i<len(p):
            if p[i]!='.':
                j=i
                while j<len(p) and p[j]!='.': j+=1
                if i>0 and j<len(p): s.add(p[i:j])
                elif i==0 and j==len(p): s.add('^'+p+'$')
                i=j
            else: i+=1
    return sorted(s,key=lambda r:(len(r),r))
if __name__=="__main__":
    print("emission table",O)
    L=6
    for kind in ("free","A"):
        cells=[(q,x) for q in ((0,1,2) if kind=="free" else (0,)) for x in (0,1)]
        for m in (range(0,3) if kind=="free" else range(1,13)):
            W=set(product(cells,repeat=L+m)) if kind=="free" and m<2 else None
            if W is None:
                # build incrementally with dedup: windows of length L+m at the bottom
                W=set(product(cells,repeat=L+m)) if len(cells)**(L+m)<2_000_000 else None
                if W is None: break
            for _ in range(m): W={U(w) for w in W}
            P=runs(W,L)
            print(kind,"lower columns",m,"windows",len(W),"complete runs",maxruns(P))
