"""Compare doors.py with brute force for every width up to 13 and up to 4 ticks."""
import doors
from mach import rows_of, tick
for code in (29132,29127,1494,14031,1611,20358,11286,23643,28724,315,14247):
    rows=rows_of(code); D=13
    f=[tick(rows,x) for x in range(1<<D)]
    for k in range(1,5):
        op,s,p=doors.doors(code,k)
        for d in range(D+1):
            L=1<<d; hit=False
            for x in range(L):
                y=x; j=0
                while j<k-1 and y<L: y=f[y]; j+=1
                if j==k-1 and y<L and f[y]>=L: hit=True;break
            pred=op[d] if d<s else op[s+(d-s)%p]
            assert hit==pred,(code,k,d,hit,pred)
print("agree: 11 tables, widths 0 to 13, 1 to 4 ticks")
