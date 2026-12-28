import sys
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'automata'))
from mach import rows_of, tick
def inv_table(rows):
    # (state, out) -> (in, next)
    t={}
    for q in range(3):
        for b in range(2):
            nq,o=rows[2*q+b]
            assert (q,o) not in t
            t[(q,o)]=(b,nq)
    return t
def inverse(rows,t,y):
    res=[]
    for first in (0,1):
        q=0;x=0
        # outputs: first, then bits of y
        b,q=t[(q,first)]; x|=b
        n=y.bit_length()+3
        ok=False
        for i in range(n+60):
            o=(y>>i)&1
            b,q=t[(q,o)]
            x|=b<<(i+1)
            if i>=y.bit_length() and tick(rows,x)==y:
                ok=True;break
            if i>=y.bit_length() and x.bit_length()<i-40: pass
        if ok: res.append(x)
    return res
if __name__=="__main__":
    code=int(sys.argv[1]); seed=int(sys.argv[2]); N=int(sys.argv[3])
    rows=rows_of(code); t=inv_table(rows)
    x=seed; out=[]
    for k in range(N):
        r=[z for z in inverse(rows,t,x)]
        if len(r)!=1: print("preimages",k,x.bit_length(),len(r)); break
        x=r[0]
        if x==seed: print("returned at",k+1); break
        if k<40: out.append(x)
        if (k+1)%(N//20)==0: print(k+1, x.bit_length())
    print(out)
