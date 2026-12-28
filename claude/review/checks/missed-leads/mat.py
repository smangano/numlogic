import sys
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'automata'))
from mach import rows_of, tick
from collections import Counter
code=int(sys.argv[1]); W=int(sys.argv[2])
rows=rows_of(code); M=Counter()
for x in range(1,1<<W):
    M[(x.bit_length(),tick(rows,x).bit_length())]+=1
for n in range(W-3,W+1):
    print(n,{m-n:c for (a,m),c in sorted(M.items()) if a==n})
print("into",W-2,{a-(W-2):c for (a,m),c in sorted(M.items()) if m==W-2})
