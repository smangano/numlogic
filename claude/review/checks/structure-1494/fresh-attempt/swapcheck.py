import random,sys
from swap import G,Gi,F
W=lambda z:z.bit_length()
def swap(y):
    # 933*2^k <-> 3*2^(k+8), k>=0 : same width k+10
    if y:
        k=(y&-y).bit_length()-1; o=y>>k
        if o==933: return 3<<(k+8)
        if o==3 and k>=8: return 933<<(k-8)
    return y
Fp=lambda x:swap(F(x))
# 1. exact list of changed inputs, two predecessors each, same widths, for all x below 2^20
N=1<<20
from collections import Counter
diff=Counter();pre=Counter()
for x in range(N):
    a=F(x);b=swap(a)
    assert W(a)==W(b)
    pre[b]+=1
    if a!=b: diff[W(x)]+=1
print("changed inputs by width of the input:",dict(sorted(diff.items())))
m=1<<16   # every y below 2^16 has all its predecessors below 2^18+...
print("every y below 2^16 has exactly two predecessors under F':",all(pre[y]==2 for y in range(m)))
# 2. orbit of 384
x=384;o=[x]
for t in range(21):x=Fp(x);o.append(x)
print("orbit of 384 under F':",o)
x=384
for r in range(2000):
    for i in range(7):x=Fp(x)
    assert x==384<<(r+1)
print("384*2^r reached after 7r ticks, checked for r up to 2000; the largest has",W(x),"bits")
assert all(6*(W(384<<(r))-143)<=7*r+41 for r in range(2001))
# the true machine on the same start
x=384;s={}
t=0
while x not in s:s[x]=t;x=F(x);t+=1
print("under the true machine 384 enters a cycle of period",t-s[x],"at tick",s[x],"largest width",max(map(W,s)))
