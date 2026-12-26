"""Permanent cuts in state A, all widths and all periods at once.  Standard library.

1. If A has no predecessor under bit b, every cut needs the driver to be constantly 1-b.
   A driver determines the high cycle (Lean: no_driver_return), so the high cycle is one
   fixed point; list the fixed points and their drivers.
2. Otherwise, for each known high cycle C and height h, build the graph on (phase, h bits below
   the cut) in which the state entering the h bits is free at every tick and the state leaving
   them is A.  Every extension by j >= h bits, of any period, is a closed walk in this graph.
   No directed cycle at height h: no extension of C by h or more bits at any period.
"""
import sys
from tree import table,scan,run
OPEN=(1494,14031,18015,1611,11286,20358,23643,28707,28724)
def cycles(T,seed=9,cap=3000):
    done=set(); res=[]
    for s in range(1<<seed):
        x=s; loc={}; path=[]
        while x not in done and x not in loc and len(path)<cap:
            loc[x]=len(path); path.append(x); x=scan(T,x)>>1
        if x in loc:
            c=path[loc[x]:]; i=c.index(min(c)); res.append(c[i:]+c[:i])
        done|=set(loc)
    return res
def alive(T,C,h):
    p=len(C); low=[scan(T,y)&1 for y in C]; succ={}; into={}
    for v in range(1<<h):
        outs=set()
        for q in range(3):
            o=0
            for i in range(h):
                q,b=T[q][v>>i&1]; o|=b<<i
            if q==0: outs.add(o)
        for t in range(p):
            e={((t+1)%p,(o|low[t]<<h)>>1) for o in outs}
            succ[t,v]=e
            for y in e: into.setdefault(y,[]).append((t,v))
    n={k:len(e) for k,e in succ.items()}; stack=[k for k in n if n[k]==0]; dead=len(stack)
    while stack:
        for y in into.get(stack.pop(),[]):
            n[y]-=1
            if n[y]==0: stack.append(y); dead+=1
    return len(n)-dead
if __name__=='__main__':
    H=int(sys.argv[1])
    for c in OPEN:
        T=table(c); cyc=cycles(T)
        pre={b:[ 'ABC'[q] for q in range(3) if T[q][b][0]==0] for b in (0,1)}
        need=[1-b for b in (0,1) if not pre[b]]
        print(c,'predecessors of A',pre,'| constant driver needed:',need or 'no','| fixed points (value, driver):',[(C[0],scan(T,C[0])&1) for C in cyc if len(C)==1],flush=True)
        extra={11286:(35545,2274912,145594370,145594580)}.get(c,())
        for s in extra:
            C=[s]
            while (y:=scan(T,C[-1])>>1)!=s: C.append(y)
            cyc.append(C)
        for C in cyc:
            if C==[0]: continue
            h=next((h for h in range(1,H+1) if not alive(T,C,h)),None)
            print('    cycle of',C[0],'period',len(C),'dies at height',h,flush=True)
    # Shorter blocks (1..7 bits) above the 11286 witnesses, by the exact return map.
    T=table(11286)
    for s in (12000,35545,2274912,145594370,145594580,582380294,2329521260,37272338875,4770859541468,
              76333752658045,4885336390188373,4885360170464175):
        C=[s]
        while (y:=scan(T,C[-1])>>1)!=s: C.append(y)
        hit=[]
        for j in range(1,8):
            f={}
            for v0 in range(1<<j):
                v=v0
                for y in C:
                    q=o=0
                    for i in range(j):
                        q,b=T[q][v>>i&1]; o|=b<<i
                    if q: v=None; break
                    v=(o|(scan(T,y)&1)<<j)>>1
                f[v0]=v
            while True:
                k={v:w for v,w in f.items() if w in f}
                if len(k)==len(f): break
                f=k
            if f: hit.append(j)
        print('11286 cycle of',s,'period',len(C),'dies at height',next((h for h in range(1,8) if not alive(T,C,h)),None),'| extensions by 1..7 bits:',hit or 'none')
