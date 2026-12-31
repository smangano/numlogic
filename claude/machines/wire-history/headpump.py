import sys
import sys, os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from ramp import *
def G(T,s,h):
    # scan head h (int, low first) from state s, no drop, flush
    q=s;i=0;y=0
    while h>>i:
        q2,o=T[q,(h>>i)&1]
        if o: y|=1<<i
        q=q2;i+=1
    for _ in range(3):
        q2,o=T[q,0]
        if o: y|=1<<i
        q=q2;i+=1
    return y
def zstate(T):
    q=0
    for _ in range(5): q=T[q,0][0]
    return q
def excess(T,s,h,N):
    e=[];x=h
    for t in range(N):
        e.append(x.bit_length()-t); x=G(T,s,x)
        if x==0: return None
    return e
if __name__=="__main__":
    for code in map(int,sys.argv[2:]):
        T=dec(code);s=zstate(T);best={}
        for h in range(1,1<<int(sys.argv[1]),2):
            e=excess(T,s,h,240)
            if e is None: continue
            g=e[-1]-e[120]
            if g<=0: continue
            d=[e[i+1]-e[i] for i in range(120,239)]
            per=next((p for p in range(1,50) if all(d[i]==d[i+p] for i in range(len(d)-p))),None)
            if per and (per,g) not in best: best[(per,g)]=h
        print(code,'zero state',s,sorted(best.items())[:8],flush=True)
