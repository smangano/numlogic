# exact balance on past words: in one tick the number of ones changes by -2 plus the number of P that run off the end
import itertools, random
def act(st,w,i):
    """send one state through w from place i; returns how many P run off the end"""
    off=0; todo=[(st,i)]
    while todo:
        s,i=todo.pop(0)
        while True:
            if s=='P' and not any(w[i:]): off+=1; break
            while i>=len(w): w.append(0)
            b=w[i]; i+=1
            if s=='P':
                if b: s='Q'
                continue
            w[i-1]=1-b
            if s=='Q':
                if b: break
                s='R'
            elif b: s='Q'
            else: todo[0:0]=[('P',i)]*3; break
    return off
def tick(w):
    r=list(w[1:]); off=act('Q',r,0) if w[0] else act('P',r,0)+act('P',r,0)
    while r and r[-1]==0: r.pop()
    return r,off
def words():
    for n in range(1,15):
        for u in itertools.product((0,1),repeat=n-1): yield list(u)+[1]
    random.seed(3)
    for _ in range(300): yield [random.getrandbits(1) for _ in range(199)]+[1]
n=0
for w in words():
    r,off=tick(w); n+=1
    assert sum(r)==sum(w)-2+off,(w,r,off)
print("ones after = ones before - 2 + P run off the end:",n,"words, all up to 14 symbols and 300 of 200 symbols")
random.seed(5); tot=t=0
for _ in range(8):
    w=[random.getrandbits(1) for _ in range(299)]+[1]
    for _ in range(400): w,off=tick(w); tot+=off; t+=1
print("average number of P run off the end per tick, random words of 300 symbols, 400 ticks: %.3f"%(tot/t))
