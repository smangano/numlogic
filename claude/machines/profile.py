import sys,random
from show import dec,step
n=int(sys.argv[1]); random.seed(1)
for line in open(sys.argv[2]):
    code,res=line.split()[0],line.split()[1]
    if res!='None': continue
    code=int(code); T=dec(code,n); row=[]
    for w in (6,10,14,20,30):
        ex=0;tr=0
        xs=range(1<<(w-1),1<<w) if w<=10 else [random.getrandbits(w-1)|(1<<(w-1)) for _ in range(300)]+[(1<<w)-1]
        for x in xs:
            seen={};t=0;m=0
            while x not in seen and t<5000:
                seen[x]=t; m=max(m,x.bit_length()); x=step(T,n,x); t+=1
            ex=max(ex,m-w); tr=max(tr,t if t>=5000 else seen[x])
        row.append(f"{ex}/{tr}")
    print(code,' '.join(f"{q}{b}>{T[q,b][0]}{T[q,b][1]}" for q in range(n) for b in range(2)),'|',' '.join(row),line.split()[-1])
