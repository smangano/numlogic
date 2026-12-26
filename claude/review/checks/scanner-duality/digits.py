"""315 and 321 in base four, without words. Standard library."""
def mk(code):
    T=[[divmod(code//6**(2*q+b)%6,2) for b in (0,1)] for q in range(3)]
    def F(x):
        q=out=i=0
        for i in range(x.bit_length()+6):
            q,o=T[q][x>>i&1]; out|=o<<i
        return out>>1
    return F
def dig(x):
    d=[]
    while x: d.append(x&3); x>>=2
    return d
def val(d): return sum(v<<2*i for i,v in enumerate(d))
for code in (315,321):
    F=mk(code); per=set()
    for x in range(1,4**7):
        d=dig(x)
        if 0 not in d:
            two=[v==2 for v in d]+[True]
            if code==315: new=[two[i]+2*two[i+1] for i in range(len(d))]
            else: new=[two[i]+2 for i in range(len(d))]
            assert val(new)==F(x),(code,x)
        path=[x]; seen={x}
        while True:
            y=F(path[-1])
            if y in seen: break
            seen.add(y); path.append(y)
        c=path[path.index(y):]
        if y: per|=set(c); assert len(c)==2
    for m in range(1,8):
        P={x for x in per if 4**(m-1)<=x<4**m}
        def ok(x):
            d=dig(x)
            if code==321: return all(v>1 for v in d)
            return d[-1]>1 and all(v in (1,2) for v in d[:-1]) and all((p==2)!=(q==2) for p,q in zip(d,d[1:]))
        want={x for x in range(4**(m-1),4**m) if ok(x)}
        reps={x for x in P if (dig(x)[-1]==2)}
        assert all((F(x) in reps)!=(x in reps) for x in P)
        print(code,m,len(P),P==want,len(reps))
