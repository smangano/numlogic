# never-rising additive score on past lists: V = sum over windows of r consecutive (capped) entries + linear excess
import sys, itertools, random, numpy as np
from ell import *
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
r=int(sys.argv[1]); c=int(sys.argv[2]); NB=int(sys.argv[3]); ORB=int(sys.argv[4])
B=c+2 # value c+1 = padding outside the list
def feats(x):
    L=ell(x); f={}
    P=[c+1]*(r-1)+[min(l,c) for l in L]+[c+1]*(r-1)
    for i in range(len(P)-r+1):
        k=0
        for v in P[i:i+r]: k=k*B+v
        f[k]=f.get(k,0)+1
    e=sum(max(l-c,0) for l in L)
    if e: f['e']=e
    return f
rows=[];wid=[];idx={}
def fid(k): return idx.setdefault(k,len(idx))
pairs=[]
seen={}
def get(x):
    if x not in seen: seen[x]=feats(x)
    return seen[x]
xs=set(range(1,1<<NB))
climb=[0xfb8efda90c9c,0xcc431e79725be3,0x1e6da0363a6e6ec,0x2dcdd990cb75382,0x65b4e32ac2294ab,0xe97afd4786190787881,0x74bd7ea3c3729b8e3d732,0xec83f2d4]
random.seed(5)
starts=climb+[random.getrandbits(60)|1<<59 for _ in range(20)]
for s0 in starts:
    y=s0
    for t in range(ORB):
        if y in xs: break
        xs.add(y); y=F(y)
MODE=sys.argv[6] if len(sys.argv)>6 else "all"
E=lambda x:(lambda L:2*len(L)+sum(L))(ell(x))
ri=[];ci=[];va=[];b=[];n=0;used=0
for x in xs:
    y=F(x); a=get(x); d=get(y)
    row={}
    for k,v in d.items(): row[fid(k)]=row.get(fid(k),0)+v
    for k,v in a.items(): row[fid(k)]=row.get(fid(k),0)-v
    for k,v in row.items():
        if v: ri.append(n);ci.append(k);va.append(v)
    ok=(MODE=="all" or E(y)==E(x)); used+=ok
    b.append(0 if ok else 1e6);n+=1
    for k,v in a.items(): ri.append(n);ci.append(fid(k));va.append(-v)
    b.append(-x.bit_length());n+=1
A=coo_matrix((va,(ri,ci)),shape=(n,len(idx))).tocsr()
PADB=float(sys.argv[5])
def pad(k):
    if k=='e': return False
    for _ in range(r):
        if k%B==c+1: return True
        k//=B
    return False
inv={v:k for k,v in idx.items()}
bnds=[(-PADB,PADB) if pad(inv[i]) else (-200,200) for i in range(len(idx))]
res=linprog(np.zeros(len(idx)),A_ub=A,b_ub=np.array(b,float),bounds=bnds,method='highs',options={'time_limit':50})
print(f"window {r} cap {c}: rows {n} features {len(idx)} -> {res.message[:90]}",flush=True)
