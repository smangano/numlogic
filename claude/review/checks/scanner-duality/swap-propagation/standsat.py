"""Longest standstill of a right edge: ticks 0 and K+1 agree in all rows, tick K differs in row H above the bottom row 0."""
import sys
from pysat.solvers import Cadical153
def feasible(K,H):
    R=H+K+6; T=K+2; S=Cadical153(); c=[0]
    def nv(): c[0]+=1; return c[0]
    X=[[[nv() for t in range(T)] for h in range(R)] for k in (0,1)]; a=S.add_clause
    for h in range(R):
        for t in (0,T-1): a([-X[0][h][t],X[1][h][t]]); a([X[0][h][t],-X[1][h][t]])
    a([X[0][H][K]]);a([-X[1][H][K]])
    for k in (0,1):
        for h in range(1,R-1):
            for t in range(T-1):
                v,u,w=X[k][h+1],X[k][h],X[k][h-1]; p=nv(); A,B,C=w[t+1],u[t],w[t]
                a([-p,A]);a([-p,B,C]);a([p,-A,-B]);a([p,-A,-C]); q,s=v[t],u[t+1]
                a([-p,q,s]);a([-p,-q,-s]);a([p,-q,s]);a([p,q,-s])
    r=S.solve(); S.delete(); return r
for K in range(1,9):
    H=1
    while feasible(K,H+1): H+=1
    # monotone in H is not assumed: test well beyond
    print("K",K,"highest row with a flip:",H,"| proved limit 2K+5 =",2*K+5,"| beyond, up to +12:",any(feasible(K,h) for h in range(H+2,H+13)),flush=True)
