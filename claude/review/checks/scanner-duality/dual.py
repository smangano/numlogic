"""Exact checks of the two claims in Codex's entry of 26 December 2026, 11:14 UTC.  Standard library only.
   Run from the repository root:  python3 -B claude/review/checks/scanner-duality/dual.py"""
import itertools, random
from collections import Counter
def table(n): return [[divmod(n//6**(2*q+b)%6,2) for b in (0,1)] for q in range(3)]
def reach(t):
    o=[0]
    for q in o:
        for b in (0,1):
            if t[q][b][0] not in o: o.append(t[q][b][0])
    return o
def finite(t,q):
    seen={}
    while q not in seen: seen[q]=len(seen); q=t[q][0][0]
    return all(t[p][0][1]==0 for p in seen if seen[p]>=seen[q])
def scan(t,q,x):
    r=i=0
    for _ in range(x.bit_length()+len(t)+1):
        q,b=t[q][x&1]; r|=b<<i; i+=1; x>>=1
    return r
def F(t,x): return scan(t,0,x)>>1
def value(t,w):
    v=0
    for q in w: v=scan(t,q,v)
    return v
def silent(t): return {q for q in range(3) if scan(t,q,0)==0}
def psi(t,w,sil):
    b=0; o=[]
    for q in w: q,b=t[q][b]; o.append(q)
    o.append(0); i=0
    while i<len(o) and o[i] in sil: i+=1
    return tuple(o[i:])
def orbit(f,x,size,cap):
    """('cycle', frozenset, x on it) or None when the cap or size limit is hit"""
    seen={}; k=0
    while x not in seen:
        if k>cap or size(x)>200: return None
        seen[x]=k; k+=1; x=f(x)
    s=seen[x]; return [y for y,i in sorted(seen.items(),key=lambda z:z[1]) if i>=s]

# 1. Periodic column words against periodic integers, every finite-to-finite table
good=[n for n in range(46656) if all(finite(table(n),q) for q in reach(table(n)))]
print("finite-to-finite tables",len(good))
random.seed(1); bad=0; tot=Counter()
for n in good:
    t=table(n); R=reach(t); sil=silent(t); f=lambda x:F(t,x)
    words=[w for L in range(5) for w in itertools.product(R,repeat=L)]
    words=random.sample(words,min(12,len(words)))+[tuple(random.choice(R) for _ in range(12)) for _ in range(3)]
    byrow={}
    for w in words:
        assert value(t,psi(t,w,sil))>>1==f(value(t,w)>>1)
        c=orbit(lambda u:psi(t,u,sil),w,len,400)
        d=orbit(f,value(t,w)>>1,int.bit_length,400)
        if c is None or d is None: tot['open']+=1; continue
        tot['cyc']+=1
        rows=[value(t,u)>>1 for u in c]
        if len(c)!=len(d) or set(rows)!=set(d): bad+=1
        for u,y in zip(c,rows):
            if byrow.setdefault(y,u)!=u: bad+=1
print(tot,"bad",bad)

# 2. Escape against the inverse scanner: all three-state tables with finite inverses, up to renaming of states
def inv(t):
    rows=[{o:(s,b) for b,(s,o) in enumerate(r)} for r in t]
    if any(len(rows[q])<2 for q in reach(t)): return None
    return [[rows[q].get(b,(0,0)) for b in (0,1)] for q in range(len(t))]
def canon(t):
    o=reach(t); return tuple(tuple((o.index(s),b) for s,b in t[q]) for q in o)
def grows(t):
    for x in range(1,400):
        y=x; seen=set()
        for k in range(1500):
            if y in seen: break
            seen.add(y); y=F(t,y)
            if y.bit_length()>120: return True
        else: raise SystemExit("undecided")
    return False
def topgain(t):
    """largest number of bits S can write above the top one of its input (exact: finite zero tails)"""
    best=0
    for q in reach(t):
        q,b=t[q][1]
        for k in range(1,2*len(t)+2):
            q,b=t[q][0]
            if b: best=max(best,k)
    return best
S={}
for n in range(46656):
    t=table(n); i=inv(t)
    if i and all(finite(t,q) for q in reach(t)) and all(finite(i,q) for q in reach(i)): S[canon(t)]=(t,i)
V={k:grows(v[0]) for k,v in S.items()}
print("three states:",len(S),"tables; (forward grows, inverse grows):",Counter((V[k],V[canon(i)]) for k,(t,i) in S.items()))
# 3. A four-state scanner whose orbit of 2 keeps growing while its inverse can never widen a row
t=[[(3,0),(1,1)],[(0,1),(3,0)],[(1,1),(3,0)],[(3,0),(2,1)]]; i=inv(t)
assert all(scan(i,0,scan(t,0,x))==x for x in range(1<<12))
print("four states: extra bits forward",topgain(t),"inverse",topgain(i))
y=2
for k in range(1,10001):
    y=F(t,y)
    if k in (10,100,1000,3000,10000): print("  tick",k,"width",y.bit_length())
