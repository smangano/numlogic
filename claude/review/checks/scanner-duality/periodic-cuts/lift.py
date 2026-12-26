"""lift.py < 'line of all.txt' d h hexblock : rebuild the integer cycle with a separate plain scan and print it as input for fertile."""
import sys
d,h,v=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3],16)
f=sys.stdin.read().split(); r0=int(f[2][::-1],2)
def F(x):                       # table 1494 from its code, no shared source with fertile.cpp
    c=1494; q=o=i=0
    while True:
        e=c//6**(2*q+(x>>i&1))%6
        if x>>i==0 and e==0 and q==0: return o>>1
        o|=(e&1)<<i; q=e>>1; i+=1
x=(r0>>d)<<h|v; C=[x]
while (y:=F(C[-1]))!=x:
    C.append(y); assert len(C)<10000
p=len(C); assert all(p%k or C[k%p]!=x for k in range(1,p))
W=max(y.bit_length() for y in C); m=min(C)
print('period',p,'least',hex(m),'widths',min(y.bit_length() for y in C),W,file=sys.stderr)
i=C.index(m); C=C[i:]+C[:i]
print(p,W,*[bin(y)[2:].zfill(W)[::-1] for y in C])
