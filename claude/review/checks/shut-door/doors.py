"""Exact test, all widths at once.  D_k = widths d such that some x < 2^d stays below 2^d for
k-1 ticks and is >= 2^d after tick k.  Reads the k scans in series; the set of joint states
reachable after d input bits is an eventually periodic sequence, so D_k is computed exactly."""
import sys
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'automata'))
from mach import rows_of
def step(rows,cs,bit):
    """returns new states and the list of wires emitted by each layer (None = nothing yet)"""
    new=list(cs);w=bit;em=[]
    for i,q in enumerate(cs):
        if w is None: em.append(None);continue
        n,o=rows[2*max(q,0)+w]; new[i]=n; w=None if q<0 else o; em.append(w)
    return tuple(new),em
def leaves_at_k(rows,k,cs,d,memo):
    """cs = joint state after d bits; feed zeros. layer i (0-based) then emits position d-1-i, d-i, ..."""
    key=(cs,min(d,k+1))
    if key in memo: return memo[key]
    pos=[d-1-i for i in range(k)]   # position each layer emits on the next feed
    s=cs;seen=set();ok=True;out=False;t=0
    while True:
        s,em=step(rows,s,0)
        for i,e in enumerate(em):
            if e and pos[i]+t>=d:
                if i<k-1: ok=False
                else: out=True
        t+=1
        if not ok: break
        if t>k+1:
            if s in seen: break
            seen.add(s)
    memo[key]=ok and out
    return memo[key]
def doors(code,k,maxd=400):
    rows=rows_of(code);cur=frozenset([(-1,)*k]);memo={};seen={};op=[]
    for d in range(0,maxd):
        op.append(any(leaves_at_k(rows,k,c,d,memo) for c in cur))
        key=(cur,min(d,k+1))
        if key in seen: return op[:-1],seen[key],d-seen[key]
        seen[key]=d
        cur=frozenset(step(rows,c,b)[0] for c in cur for b in (0,1))
    return op,None,None
if __name__=="__main__":
    K=int(sys.argv[1])
    for code in map(int,sys.argv[2:]):
        for k in range(1,K+1):
            op,s,p=doors(code,k)
            shut=[d for d in range(s,s+p) if not op[d]]
            print(code,"k",k,"small widths open:",[d for d in range(s) if op[d]],"| from",s,"period",p,"shut classes:",[d for d in shut] or "none",flush=True)
            if shut: break
