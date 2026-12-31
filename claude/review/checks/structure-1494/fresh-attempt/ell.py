# past coordinates: y = 1^l0 0 G(1^l1 0 G(1^l2 0 ...)), low bit first
import random,sys
def G(x):
    s=0;y=0;i=0
    while x or s:
        b=x&1;x>>=1
        if s==0: o=b; s=1 if b else 0
        elif s==1: o=1-b; s=0 if b else 2
        else: o=1-b; s=0
        y|=o<<i;i+=1
    return y
def Gi(y):
    s=0;x=0;i=0
    while y or s:
        o=y&1;y>>=1
        if s==0: b=o; s=1 if b else 0
        elif s==1: b=1-o; s=0 if b else 2
        else: b=1-o; s=0
        x|=b<<i;i+=1
        if i>5000: raise Exception
    return x
def F(x): return G(x)>>1
def ell(x):
    L=[];y=x
    while y:
        l=0
        while y&1: l+=1;y>>=1
        y>>=1
        L.append(l); y=Gi(y)
    return L
def back(L):
    y=0
    for l in reversed(L): y=((1<<l)-1)|(G(y)<<(l+1))
    return y
if __name__=='__main__':
    for x in range(1,20000):
        L=ell(x); assert back(L)==x
        assert ell(2*G(x))==[0]+L
    # all lists <-> all numbers
    seen=set()
    import itertools
    for K in range(1,6):
        for L in itertools.product(range(4),repeat=K):
            if L[-1]==0: continue
            x=back(list(L)); assert ell(x)==list(L); assert x not in seen; seen.add(x)
    print("bijection and shift checked")
    for x in (1,3,11,28,58,57,155,1+32*57):
        y=x
        for t in range(6): print(y,ell(y),end=' -> '); y=F(y)
        print()
