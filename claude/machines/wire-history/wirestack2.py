"""wirestack.py with cases: the bottom wire runs over the cases of wirecase.py (split by first letter), and the
J free wires above it over both first bits."""
import sys,itertools
from wirestack import *
from wirecase import split, cases_after
def firstonly(c,beta):
    if c is None: return None
    D=todict(c);tr={('d',d):{a:('d',t) for a,t in D[d].items()} for d in D}
    tr['i']={a:('d',t) for a,t in D[0].items() if a[1]==beta}
    return canon(tr,'i')
def analyse(T,bottom,r,firsts):
    M=[bottom]
    for f in firsts:
        x=widen(step(T,M[-1],first=f),r)
        if x is None: return None
        M.append(x)
    for rounds in range(80):
        old=list(M)
        for k in range(len(M)-2,-1,-1):
            M[k]=widen(restrict_down(T,M[k],M[k+1]),r)
            if M[k] is None: return None
        for k in range(1,len(M)):
            M[k]=widen(inter(M[k],step(T,M[k-1],first=firsts[k-1])),r)
            if M[k] is None: return None
        if M==old: break
    return M
def run(code,r,J,K,cap=3000):
    T=dec(code);start={widen(x,r) for x in split(L0(),1)}
    seen=set(start);todo=list(start)
    while todo:
        c=todo.pop()
        for d in cases_after(T,c,r,1):
            if d not in seen:
                seen.add(d);todo.append(d)
                if len(seen)>cap: return ('too many cases',)
    worst=0;bad=0
    for bottom in seen:
        for fb in itertools.product((0,1),repeat=J):
            M=analyse(T,bottom,r,list(fb)+[0]*K)
            if M is None: continue
            Z=M[J+1:]
            k=next((i for i in range(K) if all(bits_of(z)=={0} for z in Z[i:])),None)
            if k is None or k>K-2: return ('no bound','cases',len(seen),[sorted(bits_of(z)) for z in Z])
            worst=max(worst,k)
    return ('wires n+%d and above stay zero in the analysed stack'%worst,'cases',len(seen))
if __name__=="__main__":
    r,J,K=map(int,sys.argv[1:4])
    for code in map(int,sys.argv[4:]): print(code,r,J,K,run(code,r,J,K),flush=True)
