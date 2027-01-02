import sys; sys.path.insert(0,__import__('os').path.dirname(__file__))
from long import *
for name,s in (('40554',0),('13820',1)):
    print(name,'x column under zeros, t=12:')
    t=12; vy,vx=trace(s,t,t),trace(s,t+1,t); n=num(t,vy); u,_=fast(vx,n)
    for j in range(16):
        u,b=column(u,0); print('  ',''.join(map(str,u)),b,end=';')
    print()
    ok=True; lo=[]
    for t in range(2,601):
        vy=[(s+t-i)%2 for i in range(t)]; vx=[(s+t+1-i)%2 for i in range(t)]
        if t<60: assert (vy,vx)==(trace(s,t,t),trace(s,t+1,t))
        n=num(t,vy); uy,_=fast(vy,n); ux,_=fast(vx,n); g=1+tail(ux)[0]-tail(uy)[0]; lo.append(g-t)
    print('  gap minus t over t=2..600: min',min(lo),'max',max(lo))
    # pausing partner: widths relative to 2n, row by row
    for t in (16,32,64,128):
        vy,vx=trace(s,t,t),trace(s,t+1,t); n=num(t,vy); uy,_=fast(vy,n); ux,_=fast(vx,n)
        def widths(u,k):   # k = prefix length at time 0
            w=[k]; last=[0]*(t+1); c=u; j=0
            while any(c):
                j+=1; b=0; d=[]
                for i,q in enumerate(c):
                    q,b=R[2*q+b]; d.append(q)
                    if b: last[i+1]=j
                c=d
            return [k-i+last[i] for i in range(t+1)]
        a,b=widths(ux,t+1),widths(uy,t)
        f=[a[0]-b[0]]+[999]*t
        for i in range(1,t+1):
            f=[max(min(f[q],f[q-1] if q else 999),a[i]-b[q]) for q in range(t+1)]
        print('  t',t,'lockstep gap',a[t]-b[t],'largest before',max(p-q for p,q in zip(a,b)),'best with pauses',min(f),'x widths-2n',a[:6],'..',a[-3:],'y',b[:6],'..',b[-3:])
