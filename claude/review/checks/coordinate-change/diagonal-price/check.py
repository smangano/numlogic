"""Exact check of a diagonal window price certificate.  python3 dcheck.py cert.json [B]"""
import os, sys, json, itertools
from fractions import Fraction as Fr
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "..", "machines"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from show import dec, step
from search import build, setup, SYM
from language import image
c=json.load(open(sys.argv[1])); B=int(sys.argv[2]) if len(sys.argv)>2 else 13
code,k,KW,conv=c["code"],c["k"],c["KW"],c["conv"]; A=set(c["allowed"])
w={g:Fr(v).limit_denominator(1000) if not isinstance(v,str) else Fr(v) for g,v in c["w"].items()}
# 1. closure of the language, and the chain from all words
img=image(code,KW,conv,A); assert img<=A, "language not closed"
X=None; steps=0
while True:
    Y=image(code,KW,conv,X); steps+=1
    if Y<=A: break
    X=Y; assert steps<50
print("language closed;",len(A),"windows; reached from all words after",steps,"double levels")
# 2. weights: interior nonnegative
assert all(v>=0 for g,v in w.items() if '^' not in g and '$' not in g)
H=sum(1 for _ in range(2*(k-1)))*max(abs(v) for v in w.values())
# 3. exact longest paths
nodes,order,edges,ends=build(code,k,conv,A,KW)
val=lambda const,feat: const+sum(cnt*w.get(g,Fr(0)) for g,cnt in feat.items())
E=[(u,v,val(cn,f)) for u,v,cn,f in edges]
phi=[None]*len(order); phi[0]=Fr(0)
for it in range(len(order)+2):
    ch=False
    for u,v,x in E:
        if phi[u] is not None and (phi[v] is None or phi[u]+x>phi[v]): phi[v]=phi[u]+x; ch=True
    if not ch: break
assert not ch, "positive cycle"
worst=max(phi[u]+val(cn,f) for u,cn,f in ends if phi[u] is not None)
assert worst<=0, ("end violated",worst)
print("exact check passed:",len(order),"nodes",len(E),"edges; largest total change",worst,"; P >= length -",H)
# 4. the real machine
T,qs=setup(code); QUIET=(qs,0)
def nxt(Y,s,xbit):
    m=(s+1)//2+1
    return [((T[Y[t]][0] if t<len(Y) else 0),(T[Y[t-1]][1] if t>=1 else xbit)) for t in range(m)]
def strip(Y):
    i=0
    while i<len(Y) and Y[i]==QUIET: i+=1
    return Y[i:]
def P(Y):
    if not Y: return Fr(0)
    s='^'*(k-1)+''.join(SYM[2*q+z] for q,z in Y)+'$'*(k-1)
    return len(Y)+sum(w.get(s[i:i+k],Fr(0)) for i in range(len(s)-k+1))
def inlang(Y):
    s='^'*(KW-1)+''.join(SYM[2*q+z] for q,z in Y)
    return all(s[i:i+KW] in A for i in range(len(s)-KW+1))
par=1 if conv=='odd' else 0
cnt=0; maxw=0
for x in range(1,1<<B):
    n=x.bit_length(); Y=[(0,x&1)]; L=0; prev=None
    first=n-1+2*steps
    while L<first+40:
        Y=nxt(Y,L,(x>>(L+1))&1); L+=1
        if L>=first and L%2==par:
            U=strip(Y); assert inlang(U),(x,L); p=P(U)
            if prev is not None: assert p<=prev,(x,L); cnt+=1
            prev=p
print("real machine: P never rises on",cnt,"double levels, inputs below 2^%d"%B)
