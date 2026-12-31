"""Wire-history test with cases.  A wire's history lies in one of several r-local languages (cases).
The next wire's cases are obtained from each case by the wire step, split by the first j letters."""
import sys
from wireloc import *
sys.setrecursionlimit(100000)
def split(c,j):
    if c is None: return []
    D=todict(c);out=[]
    def rec(q,pref):
        if len(pref)==j:
            # sublanguage: pref then continue from q
            trans={('s',i):{pref[i]:('s',i+1)} for i in range(j)}
            for d in D: trans[('d',d)]={a:('d',t) for a,t in D[d].items()}
            trans[('s',j-1)]={pref[j-1]:('d',q)}
            cc=canon(trans,('s',0))
            if cc is not None: out.append(cc)
            return
        for a,t in D[q].items(): rec(t,pref+(a,))
    rec(0,())
    return out
def cases_after(T,c,r,j,first=None):
    return {widen(x,r) for x in split(step(T,c,first=first),j)} - {None}
def run(code,r,j,cap=4000):
    T=dec(code);start={widen(x,r) for x in split(L0(),j)}
    seen=set(start);todo=list(start)
    while todo:
        c=todo.pop()
        for d in cases_after(T,c,r,j):
            if d not in seen:
                seen.add(d);todo.append(d)
                if len(seen)>cap: return ('too many cases',)
    # zero phase: depth until bits all zero
    memo={}
    def depth(c,stack):
        if bits_of(c)=={0}: return 0
        if c in memo: return memo[c]
        if c in stack: raise OverflowError
        stack.add(c);m=0
        for d in cases_after(T,c,r,j,first=0): m=max(m,1+depth(d,stack))
        stack.discard(c);memo[c]=m;return m
    try:
        worst=0
        for c in seen:
            for d in cases_after(T,c,r,j,first=0): worst=max(worst,1+depth(d,set()))
        # the wire just above the input may itself be the first zero wire: cases from the free phase count as wire n
    except OverflowError:
        return ('no bound','cases',len(seen))
    return ('bound',worst,'cases',len(seen))
if __name__=="__main__":
    r,j=int(sys.argv[1]),int(sys.argv[2])
    for code in map(int,sys.argv[3:]): print(code,r,j,run(code,r,j),flush=True)
