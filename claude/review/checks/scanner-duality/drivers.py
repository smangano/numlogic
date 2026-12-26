"""(a) Return map over 138 at j low bits: all cycles and multipliers, by a second method (numpy).
(b) Which periodic drivers can have h bits below a permanent cut, at any period, and is the high part
    that emits such a driver an ordinary integer?
Usage: drivers.py [largest j] [largest driver period] [height] [codes]
"""
import sys, numpy as np
from collections import Counter
from tree import table,scan
J,P,H=map(int,sys.argv[1:4]); CODES=list(map(int,sys.argv[4:])) or [1494,1611,11286,23643]
def blocks(T,h):
    v=np.arange(1<<h,dtype=np.int64); nx=np.array([[e[0] for e in r] for r in T]); ot=np.array([[e[1] for e in r] for r in T]); res=[]
    for q0 in range(3):
        q=np.full(1<<h,q0); o=np.zeros(1<<h,dtype=np.int64)
        for i in range(h): b=v>>i&1; o|=ot[q,b]<<i; q=nx[q,b]
        res.append((q==0,o))
    return res
T=table(11286); C=[138]
while (y:=scan(T,C[-1])>>1)!=138: C.append(y)
low=[scan(T,y)&1 for y in C]
for j in range(1,J+1):
    ok,o=blocks(T,j)[0]; n=1<<j; cur=np.arange(n)
    for t in range(8): cur=np.where((cur>=0)&ok[cur],(o[cur]|low[t]<<j)>>1,-1)
    img=cur
    while True:                                  # keep points with a surviving image, then peel to cycles
        good=img>=0; keep=np.zeros(n,bool); keep[img[good]]=True
        new=np.where(keep&good,img,-1); new=np.where((new>=0)&(np.take(new,np.maximum(new,0))>=0),new,-1)
        if (new==img).all(): break
        img=new
    seen=set(); res=[]
    for s in np.flatnonzero(img>=0).tolist():
        if s in seen: continue
        c=[s]
        while (y:=int(img[c[-1]]))!=s: c.append(y)
        seen|=set(c); res.append((8*len(c),min(c)|138<<j))
    if res: print('j',j,'(period, a member at phase 138):',res,flush=True)
def lyndon(p):
    for w in range(1<<p):
        r=[(w>>i|w<<(p-i))&((1<<p)-1) for i in range(p)]
        if w==min(r) and len(set(r))==p: yield [w>>i&1 for i in range(p)]

def decode(T,d):
    """The one stream of bits whose driver is d, for tables with distinct emissions in each state."""
    p=len(d); s=[0]*p; x=[d[(t-1)%p] for t in range(p)]; seen={}; val=[0]*p; k=0
    while (key:=(tuple(s),tuple(x))) not in seen:
        seen[key]=k
        y=[next(b for b in (0,1) if T[s[t]][b][1]==x[(t+1)%p]) for t in range(p)]
        s=[T[s[t]][y[t]][0] for t in range(p)]; x=y
        for t in range(p): val[t]|=x[t]<<k
        k+=1
    start=seen[key]
    if any(v>>start for v in val): return None        # the repeating part contains a one
    for t in range(p): assert scan(T,val[t])>>1==val[(t+1)%p]
    return min(val)
for code in CODES:
    U=table(code); M=blocks(U,H); M=[(np.flatnonzero(ok),o[ok]) for ok,o in M]; tab=[]; ex=[]
    for p in range(1,P+1):
        tot=al=0
        for d in lyndon(p):
            tot+=1; live=np.ones((p,1<<H),bool)
            while True:
                old=int(live.sum())
                for t in range(p-1,-1,-1):
                    new=np.zeros(1<<H,bool); nxt=live[(t+1)%p]
                    for idx,o in M: new[idx]|=nxt[(o|d[t]<<H)>>1]
                    live[t]&=new
                k=int(live.sum())
                if k==old or k==0: break
            if k: al+=1; ex.append((''.join(map(str,d)),decode(U,d)))
        tab.append((p,al,tot))
    print(code,'height',H,'(period, admissible drivers, all primitive drivers):',tab,'integers:',[(e,len(e[0])) for e in ex if e[1] is not None],'of',len(ex),flush=True)
