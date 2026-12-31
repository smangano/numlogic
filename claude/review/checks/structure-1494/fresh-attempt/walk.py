# weight of a cascade: P 1, Q 1, R 2.  Read one symbol: the weight stays if the number of Q and R is even,
# otherwise it goes up by 1 on symbol 0 and down by 1 on symbol 1.  All words up to 9 letters, then random long ones.
import itertools, random
W={'P':1,'Q':1,'R':2}
NEXT={('P',0):(0,'P'),('P',1):(1,'Q'),('Q',0):(1,'R'),('Q',1):(0,''),('R',0):(1,'PPP'),('R',1):(0,'Q')}
def read(word,b):
    """letters act in order on the symbol b; returns the symbol written and the word that acts on the next symbol"""
    out=''
    for s in word: b,n=NEXT[s,b]; out+=n
    return b,out
w=lambda u:sum(W[c] for c in u)
def check(u):
    odd=(u.count('Q')+u.count('R'))%2
    for b in (0,1):
        assert w(read(u,b)[1])-w(u)==odd*(1 if b==0 else -1),(u,b)
for n in range(10):
    for u in itertools.product('PQR',repeat=n): check(''.join(u))
random.seed(1)
for _ in range(20000): check(''.join(random.choice('PQR') for _ in range(random.randrange(10,200))))
print("weight rule holds for every word up to 9 letters and 20,000 random words up to 199 letters")
