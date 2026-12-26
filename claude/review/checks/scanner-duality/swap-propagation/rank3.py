"""Independent check of Codex's three-tick rank. Columns are pairs of bit rows (u above w); going up one column is
v(t)=u(t+1)^(w(t+1)&(u(t)|w(t))). Random recurrent pairs on rings, binary rank of (triple-pair counts) - (counts one row up)."""
import random,sys,time
from itertools import product
R=random.Random(20261226)
def rot(x,n): return (x>>1)|((x&1)<<(n-1))
def up(s,n): u,w=s; return (rot(u,n)^(rot(w,n)&(u|w)),u)
def code(s,n):                     # column above row w: state and input of row u -> code 2q+emission, emission = w(t+1)
    u,w=s; r=[]
    for t in range(n):
        y=u>>t&1; z=w>>((t+1)%n)&1; a=w>>t&1
        q=0 if y==z else (1 if a else 2); r.append(2*q+z)
    return r
# legal triples with at least three rows of depth, from all windows
trip=set(); ctx=set()
E=lambda q,x:1494//6**(2*q+x)%6
OUT={(q,E(q,x)&1):x for q in range(3) for x in (0,1)}
def U(c): return [2*(E(c[t][0],c[t][1])>>1)+c_e(c[t+1]) for t in range(len(c)-1)]
S=set(product([(q,x) for q in range(3) for x in (0,1)],repeat=6))
for _ in range(3):
    S={tuple((E(*w[t])>>1,OUT[E(*w[t])>>1,w[t+1][1]]) for t in range(len(w)-1)) for w in S}
T=sorted(S); print("legal triples",len(T),"two-cell contexts",len({w[:2] for w in T}|{w[1:] for w in T}))
enc=lambda c:2*c[0]+(E(*c)&1)
idx={tuple(enc(c) for c in w):i for i,w in enumerate(T)}
n3=len(idx); var={}
for i in range(n3):
    for j in range(i): var[(j,i)]=len(var)
print("unknowns",len(var))
def vec(a,b,n):
    v=0; A=code(a,n);B=code(b,n)
    for t in range(n):
        i=idx[(A[t],A[(t+1)%n],A[(t+2)%n])]; j=idx[(B[t],B[(t+1)%n],B[(t+2)%n])]
        if i!=j: v^=1<<var[(min(i,j),max(i,j))]
    return v
def recurrent(n):
    s=(R.getrandbits(n),R.getrandbits(n)); seen=set()
    while s not in seen: seen.add(s); s=up(s,n)
    return s
piv={}; t0=time.time(); tried=0
def allrec(n,starts):
    done=set(); rec=set()
    for s0 in starts:
        path=[]; pos={}; x=s0
        while x not in done and x not in pos: pos[x]=len(path); path.append(x); x=up(x,n)
        if x in pos: rec.update(path[pos[x]:])
        done.update(path)
    return sorted(rec)
pool={}
for n in range(4,18):
    st=[(R.getrandbits(n),R.getrandbits(n)) for _ in range(30000)] if n>8 else [(u,w) for u in range(1<<n) for w in range(1<<n)]
    pool[n]=allrec(n,st)
print("collected in",round(time.time()-t0),"s"); t0=time.time()
print("recurrent points per ring",{n:len(set(p)) for n,p in pool.items()})
while time.time()-t0<75 and len(piv)<len(var):
    n=R.randrange(4,18); a,b=R.choice(pool[n]),R.choice(pool[n])
    for _ in range(R.randrange(4)): a=up(a,n)
    k=R.randrange(n)
    for _ in range(k): b=(rot(b[0],n),rot(b[1],n))
    if a==b: continue
    tried+=1; v=vec(a,b,n)^vec(up(a,n),up(b,n),n)
    while v:
        h=v.bit_length()-1
        if h in piv: v^=piv[h]
        else: piv[h]=v; last=tried; break
print("pairs tried",tried,"rank",len(piv),"last gain at pair",last,"| unknowns - rank =",len(var)-len(piv),"| telescoping 24*23/2 =",24*23//2)
