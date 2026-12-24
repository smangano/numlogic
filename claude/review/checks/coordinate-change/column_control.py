"""Positive control for column_price_screen.py: the same screen on any three-state table.

python3 -B claude/review/checks/coordinate-change/column_control.py CODE K G B NL [MOD]
Column word: states of scanners 0..d in column d; step = read by the passing bit, append the start state,
drop leading quiet states.  P(U) = |U| + nonnegative weights on (stacked bits, run counter, K-letter window)
+ free end terms, asked to be non-increasing on a sample.  "infeasible" excludes the form; "feasible" proves nothing.
"""
import os, sys, random, collections, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "machines"))
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from show import dec, step
code=int(sys.argv[1]); k=int(sys.argv[2]); g=int(sys.argv[3]); B=int(sys.argv[4]); NL=int(sys.argv[5])
mod=int(sys.argv[6]) if len(sys.argv)>6 else 1
T=dec(code,3)
quiet=set()
for q in range(3):
    t=q; ok=True
    for i in range(6):
        ok&=T[t,0][1]==0; t=T[t,0][0]
    if ok: quiet.add(q)
S="ABC"
def show(U): return ''.join(S[q] for q in U)
def strip(W):
    i=0
    while i<len(W) and W[i] in quiet: i+=1
    return tuple(W[i:])
def raw(W,z):
    out=[]
    for q in W:
        q2,z=T[q,z]; out.append(q2)
    out.append(0); return tuple(out)
def dstep(U): return strip(raw(U,0))
def col(x):
    W=(0,)
    for d in range(x.bit_length()): W=raw(W,(x>>d)&1)
    return strip(W)
# check: largest column word against largest width
bad=0
for x in range(1,2000):
    o=[x]
    for t in range(300): o.append(step(T,3,o[-1]))
    mw=max(v.bit_length() for v in o); U=col(x); ml=len(U)
    for d in range(300): U=dstep(U); ml=max(ml,len(U))
    if abs(ml-mw)>3 and not ml<=mw: bad+=1
print("code",code,"quiet",[S[q] for q in quiet],"width check failures",bad,flush=True)
random.seed(3); words=set(); t0=time.time()
for x in range(1,1<<B):
    U=col(x)
    for t in range(80):
        if U in words: break
        words.add(U); U=dstep(U)
for r in range(NL):
    n=random.randint(20,120); U=col(random.getrandbits(n)|(1<<(n-1)))
    for t in range(400):
        if t%7==0: words.add(U)
        U=dstep(U)
words=[U for U in words if len(U)>0]
feat={}
def fid(key):
    if key not in feat: feat[key]=len(feat)
    return feat[key]
def vec(U):
    n=len(U); st=[[] for _ in range(n+1)]; W=list(U)
    for j in range(g):
        z=0; out=[]
        for i,q in enumerate(W):
            st[i].append(z); q2,z=T[q,z]; out.append(q2)
        st[n].append(z); W=out
    s='^'*(k-1)+show(U); c=collections.Counter(); run=0
    for i in range(n):
        c[(tuple(st[i]),run%mod,s[i:i+k])]+=1
        run=run+1 if (i>0 and U[i]==U[i-1]) else 0
    c[('end',tuple(st[n]),run%mod,s[n:n+k-1])]+=1
    return c
rows=[];cols=[];vals=[];rhs=[];r=0;grow=0
for U in words:
    V=dstep(U); d=collections.Counter(vec(V) if len(V) else {}); d.subtract(vec(U))
    for key,v in d.items():
        if v: rows.append(r);cols.append(fid(key));vals.append(v)
    rhs.append(len(U)-len(V)); grow+=len(V)>len(U); r+=1
nf=len(feat); A=coo_matrix((vals,(rows,cols)),shape=(r,nf)).tocsr()
keys=sorted(feat,key=feat.get)
bounds=[((-50,50) if (key[0]=='end' or '^' in key[-1]) else (0,50)) for key in keys]
res=linprog(np.zeros(nf),A_ub=A,b_ub=np.array(rhs,float),bounds=bounds,method='highs')
print("k",k,"g",g,"mod",mod,"features",nf,"rows",r,"growing rows",grow,"feasible" if res.status==0 else "infeasible",round(time.time()-t0,1),flush=True)
