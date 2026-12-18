# diverge.py - divergence certificates ("pumping") for drop-low-wire machines.
# Certificate: seed x, block length k, words u, v, w (low wires first) with
#   F^k(u v^i w) = u v^(i+1) w   for every i >= i1,   and the orbit of x contains u v^i1 w.
# Proof of the "for every i": the stack of k copies of the table is in the same state after
# u v^i0 and u v^(i0+1), so F^k(u v^i w) = A B^(i-i0) C with |B| = |v|; equality for one i with
# (i-i0)|v| >= 2|v|+k then propagates to all larger i (both sides insert one period into a
# common periodic stretch of length >= |v|).  The script checks the state repeat and the
# equalities for all i from i0 to i1 + 3 by direct computation.
import sys
from show import dec,step
def bits(x,L): return [(x>>i)&1 for i in range(L)]
def val(bs): return sum(b<<i for i,b in enumerate(bs))
def stack_state(T,k,word):
    q=[0]*k; t=0
    for b in word:
        cur=b
        for m in range(k):
            if t<m: break
            nq,o=T[q[m],cur]; q[m]=nq
            if t==m: break
            cur=o
        t=min(t+1,k)
    return tuple(q),t
def find(T,n,seeds=range(0,64),steps=600,maxw=400,kmax=48):
    for x0 in seeds:
        orb=[x0]
        while len(orb)<steps and orb[-1].bit_length()<maxw: orb.append(step(T,n,orb[-1]))
        if orb[-1].bit_length()<maxw: continue
        N=len(orb)
        for k in range(1,kmax+1):
            t=N-1-4*k
            if t<0: break
            a,b,c=orb[t],orb[t+k],orb[t+2*k]; wa,wb=a.bit_length(),b.bit_length(); d=wb-wa
            if d<=0 or c.bit_length()-wb!=d: continue
            lcp=0
            while lcp<wa and ((a>>lcp)&1)==((b>>lcp)&1): lcp+=1
            lcs=0
            while lcs<wa and ((a>>(wa-1-lcs))&1)==((b>>(wb-1-lcs))&1): lcs+=1
            if lcp+lcs<wa: continue
            p=(max(wa-lcs,0)+lcp)//2
            u=bits(a,p); w=bits(a>>p,wa-p); v=bits(b>>p,d)
            X=lambda i: val(u+v*i+w)
            if X(1)!=b or X(2)!=c: continue
            # state repeat
            S=[stack_state(T,k,u+v*i) for i in range(0,12)]
            i0=next((i for i in range(11) if S[i]==S[i+1] and S[i][1]==k),None)
            if i0 is None: continue
            i1=i0+3+(k+d-1)//d
            ok=True
            for i in range(0,i1+4):
                y=X(i)
                for _ in range(k): y=step(T,n,y)
                if y!=X(i+1): ok=False;break
            if ok: return dict(seed=x0,t=t,k=k,u=val(u),lu=len(u),v=val(v),lv=d,w=val(w),lw=len(w))
    return None
if __name__=="__main__":
    n=int(sys.argv[1]); got=0; tot=0
    for line in open(sys.argv[2]):
        if not line.startswith("OPEN"): continue
        code=int(line.split("code=")[1].split()[0]); tot+=1
        r=find(dec(code,n),n); got+= r is not None
        print(code,line.split()[0],r,flush=True)
    print("divergence certified",got,"of",tot,file=sys.stderr)
