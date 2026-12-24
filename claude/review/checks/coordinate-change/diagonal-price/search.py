"""Exact (all lengths) search for a diagonal window price.  python3 dexact.py CODE K [odd|even] [allowed.json]"""
import os, sys, json, time, collections
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "..", "machines"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from show import dec
def setup(code):
    T=dec(code,3); quiet=set()
    for q in range(3):
        t=q; ok=True
        for i in range(6):
            ok&=T[t,0][1]==0; t=T[t,0][0]
        if ok: quiet.add(q)
    assert len(quiet)==1
    qs=quiet.pop(); assert T[qs,0]==(qs,0)
    return T,qs
SYM="abcdef"
def build(code,k,conv,allowed=None,KW=0):
    T,qs=setup(code)
    cells=[(q,z) for q in range(3) for z in range(2)]
    name={c:SYM[2*c[0]+c[1]] for c in cells}
    QUIET=(qs,0)
    st=lambda c:T[c][0]; out=lambda c:T[c][1]
    def y2(c0,c1,c2):   # Y[t-2],Y[t-1],Y[t] -> Y2[t]
        y1t=(st(c2),out(c1)); y1p=(st(c1),out(c0))
        return (st(y1t),out(y1p))
    def last(c0,c1):    # Y[n-2],Y[n-1] -> appended final cell of G(Y)
        y1=(st(c1),out(c0))
        if conv=='odd':
            e1=(0,out(c1)); return (st(e1),out(y1))
        return (0,out(y1))
    start=(QUIET,QUIET,'^'*(k-1),'^'*(k-1),'^'*max(KW-1,0))
    nodes={start:0}; order=[start]; edges=[]; ends=[]
    def gstep(gG,g2,feat):
        active = gG!='^'*(k-1)
        c=0
        if active or g2!=QUIET:
            gram=(gG+name[g2])[-k:]; feat[gram]+=1; c=1; gG=gram[1:]
        return gG,c
    i=0
    while i<len(order):
        u=order[i]; i+=1
        c0,c1,gY,gG,hist=u
        for y in cells:
            if u is start and y==QUIET: continue
            if KW:
                win=(hist+name[y])
                if len(win.replace('^',''))>=1 and allowed is not None and win not in allowed: continue
                nh=win[1:]
            else: nh=''
            feat=collections.Counter()
            ygram=(gY+name[y])[-k:]; feat[ygram]-=1; const=-1
            g2=y2(c0,c1,y); ngG,c=gstep(gG,g2,feat); const+=c
            v=(c1,y,ygram[1:],ngG,nh)
            if v not in nodes: nodes[v]=len(order); order.append(v)
            edges.append((nodes[u],nodes[v],const,feat))
        if u is not start:
            feat=collections.Counter(); const=0
            g2=last(c0,c1); ngG,c=gstep(gG,g2,feat); const+=c
            for j in range(1,k):
                feat[(gY+'$'*j)[-k:]]-=1
                if ngG!='^'*(k-1): feat[(ngG+'$'*j)[-k:]]+=1
            ends.append((nodes[u],const,feat))
    return nodes,order,edges,ends
def solve(code,k,conv,allowed=None,KW=0,cap=64,obj=False):
    t0=time.time()
    nodes,order,edges,ends=build(code,k,conv,allowed,KW)
    fid={}
    def f(g):
        if g not in fid: fid[g]=len(fid)
        return fid[g]
    for e in edges:
        for g in e[3]: f(g)
    for e in ends:
        for g in e[2]: f(g)
    nf=len(fid); nn=len(order)
    R=[];C=[];V=[];b=[]; r=0
    for (u,v,const,feat) in edges:
        for g,c in feat.items():
            if c: R.append(r);C.append(fid[g]);V.append(c)
        if u!=v:
            R.append(r);C.append(nf+u);V.append(1); R.append(r);C.append(nf+v);V.append(-1)
        b.append(-const); r+=1
    for (u,const,feat) in ends:
        for g,c in feat.items():
            if c: R.append(r);C.append(fid[g]);V.append(c)
        R.append(r);C.append(nf+u);V.append(1); b.append(-const); r+=1
    A=coo_matrix((V,(R,C)),shape=(r,nf+nn)).tocsr()
    keys=sorted(fid,key=fid.get)
    bounds=[((-cap,cap) if ('^' in g or '$' in g) else (0,cap)) for g in keys]+[(0,0)]+[(-1e5,1e5)]*(nn-1)
    cvec=np.zeros(nf+nn)
    if obj: cvec[:nf]=[0 if ('^' in g or '$' in g) else 1 for g in keys]
    res=linprog(cvec,A_ub=A,b_ub=np.array(b,float),bounds=bounds,method='highs')
    print("code",code,"k",k,conv,"KW",KW,"nodes",nn,"edges",len(edges),"features",nf,"feasible" if res.status==0 else "infeasible",round(time.time()-t0,1),flush=True)
    if res.status==0: return dict(zip(keys,res.x[:nf]))
if __name__=="__main__":
    code=int(sys.argv[1]); k=int(sys.argv[2]); conv=sys.argv[3] if len(sys.argv)>3 else 'odd'
    w=solve(code,k,conv)
    if w: json.dump(w,open(f"w_{code}_{k}_{conv}.json","w"),indent=0)
