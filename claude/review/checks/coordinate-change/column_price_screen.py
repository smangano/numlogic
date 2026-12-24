"""Sample screen for a falling quantity on column words (necessary condition only; "infeasible" excludes the form).

python3 -B .../column_price_screen.py K G B NL [MOD]: K-letter windows, G stacked scanner bits, inputs below 2^B,
NL random long orbits, run counter mod MOD.  P(U) = length + nonnegative window weights + free end terms.
"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "machines"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import random, collections, time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from column_words import *
def strip(W):
    i=0
    while i<len(W) and W[i]==0: i+=1
    return W[i:]
k=int(sys.argv[1]); g=int(sys.argv[2]); B=int(sys.argv[3]); NL=int(sys.argv[4]); mod=int(sys.argv[5]) if len(sys.argv)>5 else 1
random.seed(3)
words=set()
t0=time.time()
for x in range(1,1<<B):
    U=strip(col(x))
    for t in range(80):
        if U in words: break
        words.add(U); U=dstep(U)
for r in range(NL):
    n=random.randint(20,120)
    x=random.getrandbits(n)|(1<<(n-1))
    U=strip(col(x))
    for t in range(400):
        if t%7==0: words.add(U)
        U=dstep(U)
words=[U for U in words if len(U)>0]
feat={}
def fid(key):
    if key not in feat: feat[key]=len(feat)
    return feat[key]
def vec(U):
    n=len(U)
    # layers
    st=[[] for _ in range(n+1)]
    W=list(U)
    for j in range(g):
        z=0; out=[]
        for i,q in enumerate(W):
            st[i].append(z); q2,z=T[q,z]; out.append(q2)
        st[n].append(z); W=out
    s='^'*(k-1)+show(U)
    c=collections.Counter()
    run=0
    for i in range(n):
        c[(tuple(st[i]),run%mod,s[i:i+k])]+=1
        run = run+1 if (i>0 and U[i]==U[i-1]) else 0
    c[('end',tuple(st[n]),run%mod,s[n:n+k-1])]+=1
    return c
rows=[];cols=[];vals=[];rhs=[]
r=0
for U in words:
    V=dstep(U)
    cu=vec(U); cv=vec(V) if len(V) else collections.Counter()
    d=collections.Counter(cv); d.subtract(cu)
    for key,v in d.items():
        if v: rows.append(r);cols.append(fid(key));vals.append(v)
    rhs.append(len(U)-len(V)); r+=1
nf=len(feat)
A=coo_matrix((vals,(rows,cols)),shape=(r,nf)).tocsr()
keys=sorted(feat,key=feat.get)
cap=50
bounds=[((-cap,cap) if (key[0]=='end' or '^' in key[-1]) else (0,cap)) for key in keys]
res=linprog(np.zeros(nf),A_ub=A,b_ub=np.array(rhs,float),bounds=bounds,method='highs')
print("k",k,"g",g,"mod",mod,"features",nf,"rows",r,"status",res.status,res.message[:40],round(time.time()-t0,1),flush=True)
