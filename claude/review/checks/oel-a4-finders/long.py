"""PR 182: y = 1^t (01)^n low first, x = 2y+1. Excess width of F^t(x) over F^t(y), by brute force for small t and by columns for any t."""
import sys
R=[(0,0),(1,1),(2,0),(0,1),(0,1),(2,1)]   # state q on bit b: (next,out)
def scan_bits(q,bits):                     # full scan, two flush zeros, low first
    o=[]
    for b in bits+[0,0]: q,e=R[2*q+b]; o.append(e)
    return o
def tick(s,bits):
    o=scan_bits(s,bits)[1:]
    while o and o[-1]==0: o.pop()
    return o
def trace(s,k,t):                          # exit states of t successive ticks on a prefix of k ones (k>=t)
    w=[1]*k; v=[]
    for _ in range(t):
        q=s; o=[]
        for b in w: q,e=R[2*q+b]; o.append(e)
        v.append(q); w=o[1:]
    return v
def column(v,b):
    u=[]
    for q in v: n,b=R[2*q+b]; u.append(n)
    return u,b
def fast(v,n):                             # n copies of 01 through a column
    u=[]
    for c in v:
        if n>0: n+=2-c; u.append(2-n%2); n//=2
        else: u.append(c)
    return u,n
def tail(v):                               # zeros after the last pair: position of the last 1 leaving the bottom row
    last=0; j=0
    while any(v):
        v,b=column(v,0); j+=1
        if b: last=j
        assert j<100000
    return last,j
def num(t,v): return 3*2**t-2-sum((2-c)*2**i for i,c in enumerate(v))
if __name__=='__main__':
    # the action of 01 and 11 on one state
    for q in range(3):
        for w in ((0,1),(1,1)):
            a,e=R[2*q+w[0]]; b,f=R[2*a+w[1]]; print('state',q,'reads',w,'writes',(e,f),'goes to',b)
    for name,s in (('40554',0),('13820',1)):
        print(name,'brute force:',end=' ')
        for t in range(2,13):
            vy,vx=trace(s,t,t),trace(s,t+1,t); n=num(t,vy)
            y=[1]*t+[0,1]*n; x=[1]+y; X,Y=x,y
            for _ in range(t): X,Y=tick(s,X),tick(s,Y)
            uy,_=fast(vy,n); ux,_=fast(vx,n)
            g=1+tail(ux)[0]-tail(uy)[0]
            assert n>0 and len(X)-len(Y)==g,(t,n,len(X)-len(Y),g)
            print(f'{t}:{g}',end=' ')
        print(); print('   columns:',end=' ')
        for t in (16,32,64,100,128,200,256,400,800):
            vy,vx=trace(s,t,t),trace(s,t+1,t); n=num(t,vy); uy,_=fast(vy,n); ux,_=fast(vx,n)
            print(f'{t}:{1+tail(ux)[0]-tail(uy)[0]}',end=' ')
        t=64; vy,vx=trace(s,t,t),trace(s,t+1,t); n=num(t,vy); uy,_=fast(vy,n); ux,_=fast(vx,n)
        print(); print('   t=64 n',n,'n>0',n>0,'y column',''.join(map(str,uy)),'x column',''.join(map(str,ux))); print('   traces y',''.join(map(str,vy)),'x',''.join(map(str,vx)))
