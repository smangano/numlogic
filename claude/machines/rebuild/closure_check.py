# closure_check.py - written for paper/scanning-machines.tex (Lemma 16, Corollary 17).
# Usage: python3 -B closure_check.py KMIN KMAX [h ...]   (default h = 2 4; pure Python, slow beyond k = 8)
# Independent check of the paper step: balanced closed walks at 0 of 2^j pairs -> integer cycles of H_k.
import sys, itertools
from collections import deque
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def switched(x,k):                       # literal carry scan
    if x%2==0: return x//2
    carry,out=2,0
    for i in range(1,x.bit_length()+2):
        b=(x>>i)&1
        out|=((carry+b)%2)<<(i-1)
        if b==0: carry=max(0,carry-1)
        else: carry = 1 if (i<k and carry==0) else 2
    return out
def edge(Q,L,a):
    if a==0 and L%2==1 and 3*L+1>=2*Q: return None
    M=(T(L)+a*Q//2)%Q; N=T(M)%Q
    return M,N
def pmul(a,b):
    r=0
    while b:
        if b&1: r^=a
        a<<=1; b>>=1
    return r
def walk(Q,ctrl,start=0):
    L=start; rows=[]
    for a in ctrl:
        e=edge(Q,L,a); assert e is not None
        M,N=e; rows.append((L,a,M)); L=N
    return rows,L
def positive_return(Q,maxlen=60):
    # BFS over (vertex, weight) with weight clipped; find closed walk at 0 with weight>0
    seen={(0,0):None}; dq=deque([(0,0)])
    while dq:
        L,w=dq.popleft()
        for a in (0,1):
            e=edge(Q,L,a)
            if e is None: continue
            M,N=e; w2=w+L%2+M%2-1
            if abs(w2)>40: continue
            if N==0 and w2>0:
                path=[a]; cur=(L,w)
                while seen[cur] is not None:
                    cur,aa=seen[cur]; path.append(aa)
                return path[::-1]
            if (N,w2) not in seen:
                seen[(N,w2)]=((L,w),a); dq.append((N,w2))
def cycle_from(Q,k,ctrl):
    rows,end=walk(Q,ctrl); assert end==0
    s=len(rows); assert s&(s-1)==0
    p=[r[0]%2 for r in rows]; q=[r[2]%2 for r in rows]; a=[r[1] for r in rows]
    assert sum(p)+sum(q)==s
    d=[1 if (q[i]==1 and 3*rows[i][2]+1>=2*Q) else 0 for i in range(s)]
    E=[(a[i]*(1|(q[i]<<1)))^(d[i]<<1) for i in range(s)]
    R=[[1,3,5][p[i]+q[i]] for i in range(s)]
    # A_0 = sum_j z^j E_j prod_{u>j} R_u
    A=0; prod=1
    for j in range(s-1,-1,-1):
        A^= pmul(E[j],prod)<<j
        prod=pmul(prod,R[j])
    h=0; i=0
    while A>>i:
        if (A>>i)&1: h|=1<<(2*i)
        i+=1
    return Q*h, ''.join(str(x) for pq in zip(p,q) for x in pq)
def check(k,hs=(2,4)):
    Q=2**k
    P=positive_return(Q); rows,_=walk(Q,P)
    t=sum(r[0]%2+r[2]%2 for r in rows); u=t-len(P); assert u>0
    r=k//2
    one=[1]*(r+1)
    rr,e=walk(Q,one); assert e==0 and sum(x[0]%2+x[2]%2 for x in rr)==1
    m=1; ok=False
    while not ok:
        m*=2
        for n in range(1,m//t+1):
            j=m-n*t
            idle=m-n*len(P)-j*(r+1)
            if j>=0 and idle>=1: ok=True; break
    body=P*n+one*j
    blkA=[0]+body+[0]*(idle-1); blkB=body+[0]*idle
    res=[]
    for h in hs:
        seen=set(); count=0
        for choice in itertools.product((0,1),repeat=h):
            if choice[:h//2]==choice[h//2:]: continue
            ctrl=sum(((blkA,blkB)[c] for c in choice),[])
            x0,word=cycle_from(Q,k,ctrl)
            assert x0>0
            x=x0; orbit=[]
            for i in range(2*m*h):
                assert x%2==int(word[i]); orbit.append(x); x=switched(x,k)
            assert x==x0, "does not close"
            assert len(set(orbit))==2*m*h, "period shorter"
            mn=min(orbit)
            if mn not in seen: seen.add(mn); count+=1
        bound=(2**h-2**(h//2))/(2*m*h)
        assert count>=bound
        res.append((h,2*m*h,count))
    print(k,'return pairs',len(P),'weight',u,'m',m,res,flush=True)
hs=tuple(int(v) for v in sys.argv[3:]) or (2,4)
for k in range(int(sys.argv[1]),int(sys.argv[2])+1): check(k,hs)
