import sys
def dec(code,n):
    T={}
    for q in range(n):
        for b in range(2):
            v=code%(2*n); code//=2*n; T[q,b]=(v//2,v&1)
    return T
def step(T,n,x):
    quiet=set()
    for q in range(n):
        t=q;ok=True
        for i in range(2*n):
            ok&= T[t,0][1]==0; t=T[t,0][0]
        if ok: quiet.add(q)
    q=0;i=0;y=0
    while (x>>i) or q not in quiet:
        b=(x>>i)&1; q2,o=T[q,b]
        if o and i>0: y|=1<<(i-1)
        q=q2;i+=1
    return y
if __name__=="__main__":
    n=int(sys.argv[1]); code=int(sys.argv[2]); T=dec(code,n)
    print(' '.join(f"{q}{b}->{T[q,b][0]}/{T[q,b][1]}" for q in range(n) for b in range(2)))
    for x in (list(map(int,sys.argv[3:])) or range(1,12)):
        o=[x]
        for t in range(40): o.append(step(T,n,o[-1]))
        print(x, ' '.join(format(v,'b') if v.bit_length()<=40 else f"[{v.bit_length()}b]" for v in o[:28]))
