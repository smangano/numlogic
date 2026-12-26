"""All extensions of known cycles by j low bits for which the scan enters bit j in state A at every tick.

If that happens then F(x)>>j = F(x>>j), so the high part is a shorter cycle and the
low part is a finite system on j bits driven by the low output bit of the high part.
The search below is therefore exact for each given high cycle and each j.
Standard library only.  Usage: extend.py [largest j]
"""
import sys
J=int(sys.argv[1]) if len(sys.argv)>1 else 12
SEED=9; CAP=3000
def table(c): return [[divmod(c//6**(2*q+b)%6,2) for b in (0,1)] for q in range(3)]
def flush_quiet(T,q):
    seen=set()
    while q not in seen:
        seen.add(q); q,o=T[q][0]
        if o: return False
    return True
def scan(T,x):
    q=out=i=0
    while x or not flush_quiet(T,q):
        q,o=T[q][x&1]; out|=o<<i; x>>=1; i+=1
        assert i<10000
    return out
def cycles(T):
    done=set(); res=[]
    for s in range(1<<SEED):
        x=s; loc={}; path=[]
        while x not in done and x not in loc and len(path)<CAP:
            loc[x]=len(path); path.append(x); x=scan(T,x)>>1
        if x in loc: res.append(tuple(path[loc[x]:]))
        done|=set(loc)
    return res
def key(c): i=c.index(min(c)); return c[i:]+c[:i]
def extend(T,C,j):
    p=len(C); low=[scan(T,h)&1 for h in C]; step={}
    for v in range(1<<j):
        q=out=0
        for i in range(j):
            q,o=T[q][v>>i&1]; out|=o<<i
        if q==0:
            for t in range(p): step[t,v]=((t+1)%p,(out|low[t]<<j)>>1)
    done=set(); res=set()
    for s in step:
        n=s; loc={}; path=[]
        while n in step and n not in done and n not in loc:
            loc[n]=len(path); path.append(n); n=step[n]
        if n in loc:
            xs=tuple(C[t]<<j|v for t,v in path[loc[n]:])
            for k,x in enumerate(xs): assert scan(T,x)>>1==xs[(k+1)%len(xs)]
            res.add(key(xs))
        done|=set(loc)
    return res
OPEN=(1494,14031,18015,1611,11286,20358,23643,28707,28724)
def run(c,J):
    T=table(c); layer={key(C) for C in cycles(T)}-{(0,)}
    print(c,'cycles from inputs below 2^%d:'%SEED,len(layer),flush=True)
    known=set(layer)
    for depth in range(1,4):
        per=[]; found=set()
        for j in range(1,J+1):
            e=set().union(*[extend(T,C,j) for C in layer]) if layer else set()
            per.append(len(e)); found|=e
        print('   pass',depth,'by bits',per,'not seen before',sorted((len(x),x[0],x[0].bit_length()) for x in found-known)[:6],flush=True)
        layer=found-known; known|=found
        if not layer: break
for c in (315,321): run(c,6)
for c in OPEN: run(c,J)
