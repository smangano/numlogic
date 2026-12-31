"""Joint wire-history analysis of the wires around the top of the input.
Bottom wire: a language from the free phase (all periodic languages of wireloc are tried).  Then J wires with
free first bit and K wires with first bit 0, each refined from below (step) and from above (restrict_down),
widened to r-local languages, until nothing changes.  Reports the first zero wire index k such that wires
n+k.. carry only bit 0 in all K-k analysed wires and the top analysed wire's language is closed (its step with
first bit 0 is itself)."""
import sys
from wireloc import *
def det(init,movesf):
    trans={};todo=[init];seen={init}
    while todo:
        S=todo.pop();row={}
        for st in S:
            for a,tg in movesf(st).items(): row.setdefault(a,set()).update(tg)
        trans[S]={}
        for a,tg in row.items():
            fs=frozenset(tg);trans[S][a]=fs
            if fs not in seen: seen.add(fs);todo.append(fs)
    return canon(trans,init)
def restrict_down(T,cl,cu):
    if cl is None or cu is None: return None
    Dl=todict(cl);Du=todict(cu)
    def mv(st):
        dl,du,req=st;res={}
        for l,dl2 in Dl[dl].items():
            if req is not None and l[1]!=req: continue
            s2=T[l[0],l[1]][0]
            for beta in (0,1):
                m=(s2,beta)
                if m in Du[du]: res.setdefault(l,set()).add((dl2,Du[du][m],T[s2,beta][1]))
        return res
    return det(frozenset([(0,0,None)]),mv)
def inter(c1,c2):
    if c1 is None or c2 is None: return None
    D1=todict(c1);D2=todict(c2)
    def mv(st):
        a,b=st
        return {l:{(t,D2[b][l])} for l,t in D1[a].items() if l in D2[b]}
    return det(frozenset([(0,0)]),mv)
def analyse(T,bottom,r,J,K):
    firsts=[None]*J+[0]*K
    M=[bottom]
    for f in firsts: M.append(widen(step(T,M[-1],first=f),r))
    for rounds in range(60):
        old=list(M)
        for k in range(len(M)-2,-1,-1):
            M[k]=widen(restrict_down(T,M[k],M[k+1]),r)
        for k in range(1,len(M)):
            M[k]=widen(inter(M[k],step(T,M[k-1],first=firsts[k-1])),r)
        if any(x is None for x in M): return None,M
        if M==old: break
    return M[J+1:],M
def run(code,r,J,K):
    T=dec(code);L=widen(L0(),r);seq=[L]
    while True:
        L=widen(step(T,L),r)
        if L in seq: break
        seq.append(L)
    worst=0
    for bottom in seq:
        Z,M=analyse(T,bottom,r,J,K)
        if Z is None: continue          # no input has this bottom language with this top
        k=next((i for i in range(K) if all(bits_of(z)=={0} for z in Z[i:])),None)
        if k is None or k>K-2: return ('no bound',[sorted(bits_of(z)) for z in Z])
        top=Z[-1]
        if widen(step(T,top,first=0),r)!=top and inter(widen(step(T,top,first=0),r),top)!=widen(step(T,top,first=0),r):
            return ('top not closed',k)
        worst=max(worst,k)
    return ('bound: wires n+%d and above stay zero'%worst,'bottoms',len(seq))
if __name__=="__main__":
    r,J,K=map(int,sys.argv[1:4])
    for code in map(int,sys.argv[4:]): print(code,r,J,K,run(code,r,J,K),flush=True)
