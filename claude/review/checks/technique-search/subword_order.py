import sys, itertools
sys.path.insert(0,"claude/machines")
from show import dec, step
def sub(a,b):
    it=iter(b); return all(c in it for c in a)
for code in (14247,13815,40374,1494,14031):
    T=dec(code,3); bad=None;cnt=0;tot=0
    W=9
    F={x:format(step(T,3,x),'b')[::-1] if step(T,3,x) else '' for x in range(1<<W)}
    for v in range(1,1<<W):
        sv=format(v,'b')[::-1]
        for i in range(len(sv)):
            su=sv[:i]+sv[i+1:]
            u=int(su[::-1] or '0',2)
            tot+=1
            if not sub(F[u],F[v]):
                cnt+=1
                if bad is None: bad=(u,v)
    print(code,"subword-monotone violations",cnt,"of",tot,"first",bad)
