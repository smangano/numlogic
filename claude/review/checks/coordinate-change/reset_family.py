"""Reset-after-m-ones family: m = 3 is 1494.  m = 5 is slow; stop it by hand."""
def tick(x,m,start=0):
    acc=1 if start else 0;cnt=start;y=0;i=0
    while (x>>i) or acc:
        b=((x>>i)&1)^acc
        if b:
            cnt+=1;acc=1
            if cnt==m: acc=0;cnt=0
        else: acc=0;cnt=0
        if i>0 and b: y|=1<<(i-1)
        i+=1
        if i>x.bit_length()+3*m+5: return None
    return y
for m in (1,2,3,4,5):
    worst=0;unb=0;cyc=set();maxclimb=0
    for x in range(1,1<<14):
        seen={};v=x;t=0
        while v not in seen and t<3000 and v is not None and v.bit_length()<200:
            seen[v]=t;v=tick(v,m);t+=1
        if v in seen:
            c=v;mn=v
            while True:
                c=tick(c,m);mn=min(mn,c)
                if c==v:break
            cyc.add((mn,t-seen[v]))
            maxclimb=max(maxclimb,max(u.bit_length() for u in seen)-x.bit_length())
        else: unb+=1
        worst=max(worst,t)
    print("m",m,"unsettled",unb,"longest run",worst,"max climb",maxclimb,"cycles",sorted(cyc)[:12],len(cyc))
