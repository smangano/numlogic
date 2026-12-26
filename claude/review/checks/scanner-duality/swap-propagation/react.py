"""Reaction table: what each birth pattern forces in the next two rows down. Exhaustive windows, standard library.
Rows going down: r0, v agree on both tracks; u is the first differing row; w, z below.
Rule for consecutive rows (p,q,s) going down: s(t+1)&(q(t)|s(t)) = p(t)^q(t+1)."""
from itertools import product
from collections import defaultdict
W=7
def bits(n): return [(n>>i)&1 for i in range(W)]
B=[bits(n) for n in range(1<<W)]
def ok(p,q,s,a=0,b=W-1): return all((s[t+1]&(q[t]|s[t]))==(p[t]^q[t+1]) for t in range(a,b))
down=defaultdict(list)
for q in range(1<<W):
    for s in range(1<<W):
        # p is determined by q,s on 0..W-2
        p=tuple(q2^(s2&(q1|s1)) for q1,q2,s1,s2 in zip(B[q],B[q][1:],B[s],B[s][1:]))
        down[(p,q)].append(s)
# up map: rows (q,s)->p on W-1 ticks. enumerate r0,v from (v,u)
stat=defaultdict(lambda: defaultdict(int)); flipset=lambda x,y,lo,hi:tuple(i for i in range(lo,hi) if (x^y)>>i&1)
C=3
seen=set()
for v in range(1<<W):
    groups=defaultdict(list)
    for u in range(1<<W):
        r0=tuple(B[u and v][0:0]) # placeholder
        r0=tuple(v2^(u2&(v1|u1)) for v1,v2,u1,u2 in zip(B[v],B[v][1:],B[u],B[u][1:]))
        groups[r0].append(u)
    for r0,us in groups.items():
        for u in us:
            for x in us:
                if u==x: continue
                f=flipset(u,x,0,W)
                if f[0]!=2 or f[-1]>4: continue        # birth flips start at tick 2, inside the window
                if not (u>>2&1): continue                # track 1 has the 1 at the first flip
                pv=tuple(B[v][:-1])
                for w in down[(pv,u)]:
                    if not down[(tuple(B[u][:-1]),w)]: continue
                    for y in down[(pv,x)]:
                        if not down[(tuple(B[x][:-1]),y)]: continue
                        g=flipset(w,y,1,5)          # near flips only
                        out=flipset(w,y,0,W)
                        if any(i in (0,5,6) for i in out): continue   # drop unrelated births at the edges
                        stat[f][g]+=1
for f,d in sorted(stat.items()):
    print("birth flips",[i-2 for i in f],"-> next row flips (tick relative to first flip : count)")
    for g,n in sorted(d.items(),key=lambda z:(len(z[0]),z[0])): print("     ",[i-2 for i in g],n)
