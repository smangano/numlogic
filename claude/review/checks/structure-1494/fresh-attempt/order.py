# does one tick preserve a partial order on past words? (a preserved order with known extreme words would bound every orbit)
import itertools, random
def run(st,w):          # one state through a list of symbols (zeros beyond the end)
    w=list(w); i=0; todo=[(st,0)]
    while todo:
        s,i=todo.pop(0)
        while s:
            while i>=len(w): w.append(0)
            b=w[i]
            if s=='P':
                if b: s='Q'
                elif not any(w[i:]): s=None
            elif s=='Q':
                w[i]=1-b; s=None if b else 'R'
            else:
                w[i]=1-b
                if b: s='Q'
                else: todo[0:0]=[('P',i+1)]*3; s=None
            i+=1
    while w and w[-1]==0: w.pop()
    return tuple(w)
def tick(w):
    if not w: return ()
    return run('Q',w[1:]) if w[0] else run('P',run('P',w[1:]))
def norm(w):
    w=list(w)
    while w and w[-1]==0: w.pop()
    return tuple(w)
pre=lambda w,L:list(itertools.accumulate(list(w)+[0]*(L-len(w))))
def cmpv(f):
    return lambda a,b:all(x<=y for x,y in zip(f(a),f(b)))
L=40
suf=lambda w:list(itertools.accumulate((list(w)+[0]*(L-len(w)))[::-1]))[::-1]
alt=lambda w:[sum((-1)**i*x for i,x in enumerate(list(w)[:d])) for d in range(L)]
orders={
 'sites':cmpv(lambda w:list(w)+[0]*(L-len(w))),
 'ones in every prefix':cmpv(lambda w:pre(w,L)),
 'ones in every suffix':cmpv(suf),
 'number of ones only':cmpv(lambda w:[sum(w)]),
 'length only':cmpv(lambda w:[len(w)]),
 'length and ones':cmpv(lambda w:[len(w),sum(w)]),
 'length plus zeros':cmpv(lambda w:[2*len(w)-sum(w)]),
 'low-first number':cmpv(lambda w:[sum(x<<i for i,x in enumerate(w))]),
 'lexicographic from the front':lambda a,b:list(a)+[0]*(L-len(a))<=list(b)+[0]*(L-len(b)),
}
words=sorted({norm(w) for w in itertools.product((0,1),repeat=8)})
t={w:tick(w) for w in words}
for name,le in orders.items():
    ok=bad=rev=0
    for a in words:
        for b in words:
            if a!=b and le(a,b):
                x,y=t[a],t[b]
                if le(x,y): ok+=1
                else: bad+=1
                if le(y,x): rev+=1
    print(f"{name:32s} comparable pairs {ok+bad:6d}  kept {ok/(ok+bad):.3f}  reversed {rev/(ok+bad):.3f}")
