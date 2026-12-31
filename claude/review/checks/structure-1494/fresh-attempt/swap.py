# A copy F' of 1494 that differs from it on four inputs per width and has an escaping orbit.
# u = fixed odd word; x_n = u*2^(n-|u|); after s ticks the true machine first reaches width n+1 at y_n = G^s(u)*2^(n-|u|-s).
# F' = swap(y_n <-> x_(n+1)) after F.
import sys
def G(x):
    q=0;i=0;y=0
    while (x>>i) or q:
        b=(x>>i)&1
        if q==0:o,q=b,(1 if b else 0)
        elif q==1:o,q=(1,2) if b==0 else (0,0)
        else:o,q=1-b,0
        y|=o<<i;i+=1
    return y
def Gi(y):
    q=0;i=0;x=0
    while (y>>i) or q:
        o=(y>>i)&1
        if q==0:b,q=o,(1 if o else 0)
        elif q==1:b,q=(0,2) if o==1 else (1,0)
        else:b,q=1-o,0
        x|=b<<i;i+=1
    return x
F=lambda x:G(x)>>1
odd=lambda z:z>>((z&-z).bit_length()-1)
def climb(u,cap=400):
    """moves of u*2^big until the width first exceeds the start"""
    w=u.bit_length();z=u;path=[w]
    for s in range(1,cap):
        z=G(z);path.append(z.bit_length()-s)
        if path[-1]>w:return s,z,path
        if path[-1]<w-12:return None
    return None
if __name__=="__main__":
    best=[]
    for u in range(1,1<<13,2):
        r=climb(u)
        if r and r[0]>=6:best.append((r[0],u,r[2]))
    best.sort(key=lambda a:(a[1].bit_length(),a[0]))
    for b in best[:8]:print(b)
    print(len(best),"odd words below 2^13 whose shielded climb takes at least 6 ticks; longest",max(best)[:2])
