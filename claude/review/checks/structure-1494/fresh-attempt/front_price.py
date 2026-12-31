# python3 front_price.py m : best average price per tick for windows of m letters (see the README). The price may see the first letters after the resting block.
import sys, time, numpy as np
from collections import defaultdict
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
m=int(sys.argv[1]); B=float(sys.argv[2]) if len(sys.argv)>2 else 200
NX=[[0,1],[2,0],[0,0]]; OUT=[[0,1],[1,0],[1,0]]
def cell(b,w):
    o=[]
    for s in w: o.append(NX[s][b]); b=OUT[s][b]
    return tuple(o)
law={(0,)*m:1.0}
for it in range(4000):
    n=defaultdict(float)
    for w,p in law.items():
        for b in (0,1): n[cell(b,w)]+=p/2
    d=sum(abs(n.get(k,0)-law.get(k,0)) for k in set(n)|set(law)); law=dict(n)
    if d<1e-14: break
W=set()
for u in law:
    for k in range(m+1): W.add((0,)*k+u[:m-k])
nz=lambda w:sum(1 for s in w if s)&1
# states: 'S' = only A so far ; ('E',letters since the first non-A), fewer than m-1 of them ; ('G',parity before, last m-1 letters)
def par(q):
    if q=='S': return 0
    if q[0]=='E': return nz(q[1])
    return (q[1]+nz(q[2]))&1
def lastw(q):
    if q=='S': return (0,)*(m-1)
    if q[0]=='E': return (0,)*(m-1-len(q[1]))+q[1]
    return q[2]
def step(q,s):
    if q=='S':
        if s==0: return 'S'
        w=(s,)
        return ('E',w) if m-1>1 else ('G',0,w)
    if q[0]=='E':
        w=q[1]+(s,)
        return ('E',w) if len(w)<m-1 else ('G',0,w)
    w=q[2]+(s,)
    return ('G',(q[1]+(w[0]!=0))&1,w[1:])
var={}
V=lambda k: var.setdefault(k,len(var))
start=('S','S'); seen={start}; todo=[start]; edges=[]
while todo:
    x=todo.pop(); q,qi=x; b=par(q)
    for s in (0,1,2):
        if lastw(q)+(s,) not in W: continue
        s2=NX[s][b]
        y=(step(q,s),step(qi,s2)); edges.append((x,s,s2,y))
        if y not in seen: seen.add(y); todo.append(y)
rows=[];cols=[];vals=[];rhs=[];n=0
def add(terms,r):
    global n
    acc=defaultdict(float)
    for c,v in terms:
        if v is not None: acc[v]+=c
    for v,c in acc.items():
        if c: rows.append(n);cols.append(v);vals.append(c)
    rhs.append(r); n+=1
phi=lambda q,s: None if (q=='S' and s==0) else V(('phi',q,s))
f=lambda q: None if q=='S' else V(('f',q))
H=lambda x: None if x==start else V(('H',x))
for x,s,s2,y in edges:
    add([(1,H(x)),(1,phi(x[1],s2)),(-1,phi(x[0],s)),(-1,H(y))],0)
for x in seen:
    if x[0]!='S': add([(1,H(x)),(1,f(x[1])),(-1,f(x[0]))],-1)
obj=np.zeros(len(var))
for w,p in law.items():
    for pr in (0,1):
        k=('phi',('G',pr,w[:-1]),w[-1])
        if k in var: obj[var[k]]+=p/2
        elif p>1e-12: print("window never met:",k,p)
A=coo_matrix((vals,(rows,cols)),shape=(n,len(obj))).tocsr()
t=time.time()
r=linprog(obj,A_ub=A,b_ub=rhs,bounds=(-B,B),method='highs',options={'time_limit':100})
print(f"m={m}: {len(law)} words, product states {len(seen)}, variables {len(obj)} constraints {n}: {r.message[:45]} least mean price per tick {r.fun} ({time.time()-t:.1f}s)",flush=True)
if r.fun is not None and len(sys.argv)>3:
    import pickle; pickle.dump(({k:r.x[v] for k,v in var.items()},law),open(sys.argv[3],'wb'))
