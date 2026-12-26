"""Can a new disagreement last N rows while the flips of every two consecutive rows fit in K ticks? SAT, both tracks explicit.
Rows go down: 0,1 agree on both tracks, row 2 is the birth. Rule for consecutive rows v,u,w: w(t+1)&(u(t)|w(t)) = v(t)^u(t+1)."""
import sys,time
from pysat.solvers import Cadical153
def solve(K,N,limit=None,show=False):
    R=N+4; T=2*K+N+8; S=Cadical153(); c=[0]
    def nv(): c[0]+=1; return c[0]
    X=[[[nv() for t in range(T)] for r in range(R)] for k in (0,1)]; Dv=[[nv() for t in range(T)] for r in range(R)]
    add=S.add_clause
    for r in range(R):
        for t in range(T):
            a,b,d=X[0][r][t],X[1][r][t],Dv[r][t]
            add([-d,a,b]);add([-d,-a,-b]);add([d,-a,b]);add([d,a,-b])
            if r<2: add([-d])
    for k in (0,1):
        for r in range(R-2):
            v,u,w=X[k][r],X[k][r+1],X[k][r+2]
            for t in range(T-1):
                p=nv(); a,b,e=w[t+1],u[t],w[t]            # p = a&(b|e)
                add([-p,a]);add([-p,b,e]);add([p,-a,-b]);add([p,-a,-e])
                q,s=v[t],u[t+1]                            # p = q^s
                add([-p,q,s]);add([-p,-q,-s]);add([p,-q,s]);add([p,q,-s])
    add(Dv[2])
    for r in range(R):
        for t in (0,1,T-2,T-1): add([-Dv[r][t]])          # no flips at the frame, where a rule is missing
    # L[r][t] true if window of pair (r,r+1) starts at <= t (monotone); flips in [start,start+K-1]
    P=[[nv() for t in range(T)] for r in range(R)]
    for r in range(2,R-1):
        for t in range(T-1): add([-P[r][t],P[r][t+1]])
        add([P[r][T-1]])
        for t in range(T):
            for q in (r,r+1):
                add([-Dv[q][t],P[r][t]])                  # start <= t
                if t>=K: add([-Dv[q][t],-P[r][t-K]])      # start > t-K
    t0=time.time(); ok=S.solve(); el=time.time()-t0
    if ok and show:
        m=set(x for x in S.get_model() if x>0)
        for r in range(R): print("%3d "%(r-2)+''.join(('#' if X[0][r][t] in m else 'o') if Dv[r][t] in m else ('1' if X[0][r][t] in m else '0') for t in range(T)))
    S.delete(); return ok,el
if __name__=="__main__":
    K=int(sys.argv[1])
    if len(sys.argv)>2: print(solve(K,int(sys.argv[2]),show=True)); sys.exit()
    N=1; t0=time.time(); 
    while time.time()-t0<60 and N<=80:
        ok,el=solve(K,N)
        if not ok: print("K",K,"longest",N-1,"rows (window free to jump), last check %.1f s"%el,flush=True); break
        N+=1
    else: print("K",K,"still possible at",N-1,"rows, stopped",flush=True)
