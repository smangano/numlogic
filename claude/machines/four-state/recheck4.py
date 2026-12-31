import sys
from ramp4 import *
def bits(s): return [] if s=='-' else [int(c) for c in s]
def one(line):
    f=line.split();code=int(f[0]);d=dict(kv.split('=') for kv in f[1:11])
    cert=(bits(d['r']),bits(d['A']),bits(d['a']),bits(d['B']),bits(d['c']))+tuple(int(d[k]) for k in ('p','dj','dt','J0','t0'))
    r,g,a,v,c,p,dj,dt,J0,t0=cert;T=dec(code)
    if not check(T,cert): return code,False,0
    for j in range(J0,J0+4):
        for t in range(t0,t0+4):
            if power(T,val(r+g*j+a+v*t+c),p)!=val(r+g*(j+dj)+a+v*(t+dt)+c): return code,False,0
    N=10;j,t=(J0-dj*N if dj<0 else J0),(t0-dt*N if dt<0 else t0)
    x=val(r+g*j+a+v*t+c);gain=dj*len(g)+dt*len(v)
    ok=power(T,x,p*N).bit_length()-x.bit_length()==gain*N
    used=(-dj*len(g) if dj<0 else 0)+(-dt*len(v) if dt<0 else 0)
    return code,ok,(gain,used)
if __name__=="__main__":
    from multiprocessing import Pool
    from collections import Counter
    from fractions import Fraction
    C=Counter();bad=0
    with Pool(4) as p:
        for code,ok,gu in p.imap(one,open(sys.argv[1]),chunksize=50):
            if not ok: bad+=1
            else: C[Fraction(gu[0],gu[1])]+=1
    print('bad',bad,'ok',sum(C.values()));print(sorted(C.items(),key=lambda kv:-kv[1])[:8])
