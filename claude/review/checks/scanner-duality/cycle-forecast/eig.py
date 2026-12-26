"""Spectrum of one lap of the random-driven rows under a fixed boundary of a known cycle.
tr(P^m) = sum of lambda^m = cyclic histories of m laps at that level, divided by 2^(lap*m)."""
import sys,numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import LinearOperator,eigs
sys.path.insert(0,__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','swap-propagation'))
from common import *
def lapop(r,h0,k):
    g=len(r); n=1<<k; x=np.arange(n,dtype=np.int64); Ms=[]
    for t in range(g):
        u,v,u1=(r[t]>>h0)&1,(r[t]>>(h0+1))&1,(r[(t+1)%g]>>h0)&1
        X=x|(u<<k)|(v<<(k+1)); rows=[];cols=[]
        for b in (0,1):
            y=np.full(n,b,dtype=np.int64)
            for h in range(1,k+1):
                z=((X>>(h+1))&1)^(((y>>(h-1))&1)&(((X>>h)|(X>>(h-1)))&1)); y|=z<<h
            ok=(y>>k)==u1; rows.append(y[ok]&(n-1)); cols.append(x[ok])
        i=np.concatenate(rows); j=np.concatenate(cols); Ms.append(sp.csr_matrix((np.full(len(i),.5),(i,j)),shape=(n,n)))
    return Ms
def spec(r,h0,k,nev=60):
    Ms=lapop(r,h0,k); n=1<<k
    if k<=9:
        M=np.eye(n)
        for A in Ms: M=A@M
        return np.sort_complex(np.linalg.eigvals(M))[::-1]
    def mv(z):
        for A in Ms: z=A@z
        return z
    return eigs(LinearOperator((n,n),matvec=mv,dtype=float),k=nev,which='LM',return_eigenvectors=False,tol=1e-8,ncv=2*nev+20)
if __name__=="__main__":
    W=orbit(0x2c51ad79ef1bf331b4d6ca2f8b); h0=int(sys.argv[1])
    for k in map(int,sys.argv[2:]):
        e=spec(W,h0,k); e=e[np.argsort(-abs(e))]
        print("cut",h0,"rows",k,"top |lambda|",np.round(abs(e[:8]),4),"| sum of powers",{m:float('%.3g'%(e**m).sum().real) for m in (1,2,4,8)},flush=True)
