"""Closed local languages of diagonal words: A_0 = all KW-windows, A_{j+1} = windows of strip(G(L_{A_j}))."""
import os, sys, json
from search import setup, SYM, solve
def image(code,KW,conv,allowed):
    T,qs=setup(code)
    cells=[(q,z) for q in range(3) for z in range(2)]
    name={c:SYM[2*c[0]+c[1]] for c in cells}
    QUIET=(qs,0); st=lambda c:T[c][0]; out=lambda c:T[c][1]
    def y2(c0,c1,c2):
        return (st((st(c2),out(c1))),out((st(c1),out(c0))))
    def last(c0,c1):
        y1=(st(c1),out(c0))
        if conv=='odd': return (st((0,out(c1))),out(y1))
        return (0,out(y1))
    P='^'*(KW-1)
    start=(QUIET,QUIET,P,P); seen={start}; order=[start]; res=set(); i=0
    def g(hG,g2):
        if hG==P and g2==QUIET: return hG
        win=hG+name[g2]; res.add(win); return win[1:]
    while i<len(order):
        u=order[i]; i+=1; c0,c1,hY,hG=u
        for y in cells:
            if u is start and y==QUIET: continue
            win=hY+name[y]
            if allowed is not None and win not in allowed: continue
            v=(c1,y,win[1:],g(hG,y2(c0,c1,y)))
            if v not in seen: seen.add(v); order.append(v)
        if u is not start: g(hG,last(c0,c1))
    return res
def chain(code,KW,conv,maxit=60):
    A=None; hist=[]
    for j in range(maxit):
        B=image(code,KW,conv,A)
        if A is not None: assert B<=A
        hist.append(len(B))
        if A is not None and B==A: break
        A=B
    return A,hist
if __name__=="__main__":
    code=int(sys.argv[1]); k=int(sys.argv[2]); KW=int(sys.argv[3]); conv=sys.argv[4]
    A,hist=chain(code,KW,conv); print("window counts",hist,flush=True)
    w=solve(code,k,conv,A,KW,obj=True)
    if w:
        json.dump({"code":code,"k":k,"KW":KW,"conv":conv,"allowed":sorted(A),"w":w,"steps":len(hist)-1},open(f"cert_{code}_{k}_{KW}_{conv}.json","w"))
