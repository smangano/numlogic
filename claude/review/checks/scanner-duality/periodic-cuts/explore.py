"""Follow continuations from the known 1494 cycles.  explore.py seconds H cap D"""
import subprocess,sys,re,time,heapq
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
T,H,cap,D=int(sys.argv[1]),*sys.argv[2:5]; t0=time.time()
def F(x):
    q=o=i=0
    while True:
        e=1494//6**(2*q+(x>>i&1))%6
        if x>>i==0 and e==0 and q==0: return o>>1
        o|=(e&1)<<i; q=e>>1; i+=1
def orbit(x):
    C=[x]
    while (y:=F(C[-1]))!=x:
        C.append(y); assert len(C)<100000
    i=C.index(min(C)); return C[i:]+C[:i]
def line(C):
    W=max(y.bit_length() for y in C); return ' '.join([str(len(C)),str(W)]+[bin(y)[2:].zfill(W)[::-1] for y in C])
known={}; todo=[]
def add(C,src):
    if C[0] in known: return
    known[C[0]]=(len(C),src); heapq.heappush(todo,(-len(C),C[0].bit_length(),C[0]))
    if src: print(len(C),C[0].bit_length(),hex(C[0]),'from',src[0],'cut',src[1:],'%.0fs'%(time.time()-t0),flush=True)
for f in sys.argv[5:]:
    for l in open(f): add(orbit(int(l.split()[2][::-1],2)),None)
def work(x):
    C=orbit(x)
    try: out=subprocess.run(['./fertile',H,cap,D,'all'],input=line(C),capture_output=True,text=True,timeout=max(1,min(150,T-(time.time()-t0)))).stdout
    except subprocess.TimeoutExpired: return x,C,None
    return x,C,out
done=0; late=0; run=set()
with ThreadPoolExecutor(4) as ex:
    while (todo or run) and time.time()-t0<T:
        while todo and len(run)<4: run.add(ex.submit(work,heapq.heappop(todo)[2]))
        fin,run=wait(run,return_when=FIRST_COMPLETED)
        for r in fin:
            x,C,out=r.result(); done+=1
            if out is None: late+=1; continue
            for d,h,L,v in re.findall(r'\[(\d+),(\d+),(\d+),([0-9a-f]+)\]',out):
                N=orbit((C[0]>>int(d))<<int(h)|int(v,16))
                if len(N)%len(C)==0 or len(N)>len(C): add(N,(hex(x)[:12]+'/%d'%x.bit_length(),int(d),int(h)))
from collections import Counter
print('explored',done,'timed out',late,'left',len(todo),'cycles by period',sorted(Counter(p for p,_ in known.values()).items()))
