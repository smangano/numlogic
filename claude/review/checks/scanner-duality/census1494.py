"""Every 1494 cycle in the lists of structure-1494/ring.c: can it carry a permanent cut?  Usage: census1494.py H list files"""
import sys
H=int(sys.argv[1]); files=sys.argv[2:]; sys.argv=['x','0','0',str(H),'1494']
src=open(__file__.replace('census1494.py','drivers.py')).read().replace('print(code','0 and print(code'); exec(src)
from collections import Counter
U=table(1494); M=blocks(U,H); M=[(np.flatnonzero(ok),o[ok]) for ok,o in M]
def height(d):
    p=len(d); live=np.ones((p,1<<H),bool)
    while True:
        old=int(live.sum())
        for t in range(p-1,-1,-1):
            new=np.zeros(1<<H,bool); nxt=live[(t+1)%p]
            for idx,o in M: new[idx]|=nxt[(o|d[t]<<H)>>1]
            live[t]&=new
        k=int(live.sum())
        if k in (0,old): return k
seen={}
for f in files:
    for line in open(f):
        if not line.startswith('D '): continue
        w=line.split()[2]
        for u in (w,w[::-1]):
            q=next(i for i in range(1,len(u)+1) if len(u)%i==0 and u==u[:i]*(len(u)//i)); u=u[:q]
            u=min(u[i:]+u[:i] for i in range(q))
            if u in seen: continue
            d=list(map(int,u)); seen[u]=(decode(U,d),)
ints={u:v[0] for u,v in seen.items() if v[0]}
print('positive integer cycles by least period',sorted(Counter(map(len,ints)).items()))
print('able to carry a cut with',H,'or more bits:',[(u,v) for u,v in ints.items() if height(list(map(int,u)))])
# Shorter blocks (1..H-1 bits): run the exact return map of each cycle.
hits=0
for u,m in ints.items():
    C=[m]
    while (y:=scan(U,C[-1])>>1)!=m: C.append(y)
    low=[scan(U,y)&1 for y in C]
    for j in range(1,H):
        B=blocks(U,j)[0]; ok=B[0].tolist(); o=B[1].tolist(); alivep=set(range(1<<j))
        def ret(v):
            for b in low:
                if not ok[v]: return None
                v=(o[v]|b<<j)>>1
            return v
        f={v:ret(v) for v in alivep}
        while True:
            k={v:w for v,w in f.items() if w in f}
            if len(k)==len(f): break
            f=k
        hits+=len(f)
print('cycles with an extension by 1 to',H-1,'bits:',hits)
