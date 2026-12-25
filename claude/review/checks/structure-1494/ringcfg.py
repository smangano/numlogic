"""Ring configuration of a cycle at time j: letters 0=(0,A) 1=(1,A) 2=(1,B) 3=(0,C) for cell t = (bit j of row t, state after column j on tick t)."""
import sys
from scan import F
def config(x,p,j):
    rows=[]
    y=x
    for _ in range(p): rows.append(y); y=F(y)
    assert y==x
    out=[]
    for r in rows:
        q=0
        for i in range(j+1):
            b=(r>>i)&1
            if q==0: q=1 if b else 0
            elif q==1: q=2 if (b^1) else 0
            else: q=0
        out.append({(0,0):'0',(1,0):'1',(1,1):'2',(0,2):'3'}[(b,q)])
    return ''.join(out)
if __name__=="__main__":
    x=int(sys.argv[1],16); p=int(sys.argv[2]); j=int(sys.argv[3]); rep=int(sys.argv[4]) if len(sys.argv)>4 else 1
    print(config(x,p,j)*rep)
