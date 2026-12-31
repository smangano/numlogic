"""Like wirelang.py, but each wire language is widened to the language given by its factors of length r
and its prefixes of length r-1 (a finite domain, so the sequence over wires is eventually periodic)."""
import sys
from wirelang import *
def factors(c,r):
    D=todict(c);F=set();P=set()
    # reachable states
    def walk(q,n):
        if n==0: return [()]
        return [(a,)+w for a,t in D[q].items() for w in walk(t,n-1)]
    for q in D:
        for w in walk(q,r): F.add(w)
    for w in walk(0,r-1): P.add(w)
    return frozenset(F),frozenset(P)
def build(F,P,r):
    # DFA: states = words of length < r-1 that are prefixes (initial phase) and (r-1)-windows
    trans={}
    pre={()}
    for p in P:
        for i in range(len(p)+1): pre.add(p[:i])
    wins={f[:-1] for f in F}|{f[1:] for f in F}
    for u in pre:
        if len(u)<r-1:
            trans[('p',u)]={}
            for a in LAB:
                v=u+(a,)
                if v in pre: trans[('p',u)][a]=('p',v) if len(v)<r-1 else ('w',v)
    for u in wins:
        trans.setdefault(('w',u),{})
        for a in LAB:
            if u+(a,) in F: trans[('w',u)][a]=('w',(u+(a,))[1:])
    init=('p',()) if r>1 else ('w',())
    for q in list(trans):
        for a,t in list(trans[q].items()):
            if t not in trans: trans[t]={}
    return canon(trans,init)
def widen(c,r):
    if c is None: return None
    F,P=factors(c,r); return build(F,P,r)
def run(code,r,maxk=12):
    T=dec(code);L=widen(L0(),r);seq=[L]
    while True:
        L=widen(step(T,L),r)
        if L is None: return ('empty',)
        if L in seq: break
        seq.append(L)
        if len(seq)>300: return ('long',)
    cyc=seq[seq.index(L):];worst=0
    for L in seq:
        Z=widen(step(T,L,first=0),r);k=1;seen=[]
        while Z is not None and bits_of(Z)!={0}:
            if Z in seen or k>maxk: return ('no bound','wires',len(seq),'period',len(cyc))
            seen.append(Z);Z=widen(step(T,Z,first=0),r);k+=1
        worst=max(worst,k)
    return ('bound',worst,'wires',len(seq),'period',len(cyc))
if __name__=="__main__":
    r=int(sys.argv[1])
    for code in map(int,sys.argv[2:]): print(code,r,run(code,r),flush=True)
