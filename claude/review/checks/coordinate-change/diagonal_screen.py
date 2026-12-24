"""Rows and columns together: read the tick diagram along antidiagonals t + d = s.

Cell t of level s holds the pair (state of scanner t at column s - t, bit entering it).  Level s + 1 is a local
rule: cell t takes its new state from cell t and its bit from cell t - 1 (a one-way cellular automaton); a new
scanner is appended every second level and leading quiet pairs are dropped.  Active length is about width / 2.

python3 -B claude/review/checks/coordinate-change/diagonal_screen.py CODE K B NL
Screen: P(Y) = |Y| + nonnegative weights on K-pair windows + free end terms, non-increasing over two levels,
on an odd-level sample. Floating-point fit with a cap of 50. See experiments/diagonal-screen for exact checks.
"""
import os, sys, random, collections, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "machines"))
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from show import dec, step
code=int(sys.argv[1]); k=int(sys.argv[2]); B=int(sys.argv[3]); NL=int(sys.argv[4])
T=dec(code,3)
quiet=set()
for q in range(3):
    t=q; ok=True
    for i in range(6):
        ok&=T[t,0][1]==0; t=T[t,0][0]
    if ok: quiet.add(q)
def nxt(Y,s,xbit):
    """level s -> level s+1 (unstripped, index = scanner number)"""
    m=(s+1)//2+1; out=[]
    for t in range(m):
        q=T[Y[t]][0] if t<len(Y) else 0
        z=T[Y[t-1]][1] if t>=1 else xbit
        out.append((q,z))
    return out
def levels(x,S):
    Y=[(0,x&1)]; res=[]
    for s in range(S):
        Y=nxt(Y,s,(x>>(s+1))&1); res.append(Y)
    return res
def strip(Y):
    i=0
    while i<len(Y) and Y[i][0] in quiet and Y[i][1]==0: i+=1
    return tuple(Y[i:])
# check against the real tick: active length ~ width/2
bad=0
for x in range(1,1500):
    o=[x]
    for t in range(200): o.append(step(T,3,o[-1]))
    mw=max(v.bit_length() for v in o)
    ml=max(len(strip(Y)) for Y in levels(x,400))
    if not (mw/2-3<=ml<=mw/2+3): bad+=1
print("code",code,"length check failures",bad,flush=True)
sym=lambda p:"abcdef"[2*p[0]+p[1]]
def vec(Y):
    s='^'*(k-1)+''.join(sym(p) for p in Y)+'$'*(k-1); c=collections.Counter()
    for i in range(len(s)-k+1): c[s[i:i+k]]+=1
    return c
random.seed(3); pairs={}; t0=time.time()
def add(x,S,every):
    n=x.bit_length(); L=levels(x,n+S)
    for s in range(n+ (n&1),n+S-2,every):   # L[0] is level 1, so these source levels are odd
        U=strip(L[s]); V=strip(L[s+2])
        if U and U not in pairs: pairs[U]=V
for x in range(1,1<<B): add(x,60,2)
for r in range(NL):
    n=random.randint(20,100); add(random.getrandbits(n)|(1<<(n-1)),600,14)
feat={}
def fid(key):
    if key not in feat: feat[key]=len(feat)
    return feat[key]
rows=[];cols=[];vals=[];rhs=[];r=0;grow=0
for U,V in pairs.items():
    d=collections.Counter(vec(V) if V else {}); d.subtract(vec(U))
    for key,v in d.items():
        if v: rows.append(r);cols.append(fid(key));vals.append(v)
    rhs.append(len(U)-len(V)); grow+=len(V)>len(U); r+=1
nf=len(feat); A=coo_matrix((vals,(rows,cols)),shape=(r,nf)).tocsr()
keys=sorted(feat,key=feat.get)
bounds=[((-50,50) if ('^' in key or '$' in key) else (0,50)) for key in keys]
res=linprog(np.zeros(nf),A_ub=A,b_ub=np.array(rhs,float),bounds=bounds,method='highs')
verdict = {0: "feasible", 2: "infeasible"}.get(res.status, "inconclusive")
print("k",k,"features",nf,"rows",r,"growing rows",grow,verdict,"status",res.status,round(time.time()-t0,1),flush=True)
