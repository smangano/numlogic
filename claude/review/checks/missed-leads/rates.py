import sys
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'automata'))
from mach import rows_of, tick
from back import inv_table, inverse
rows=rows_of(11286); t=inv_table(rows)
N=5000
for seed in [16,1024,2**20,2**33+1,12345678901]:
    x=seed; per=None
    for k in range(N):
        x=tick(rows,x)
        if x==seed: per=k+1;break
    f=x.bit_length()
    if per: print(seed,"cycle",per); continue
    x=seed
    for k in range(N):
        r=inverse(rows,t,x); assert len(r)==1; x=r[0]
    print(seed,"fwd bits/tick %.4f"%((f-seed.bit_length())/N),"back %.4f"%((x.bit_length()-seed.bit_length())/N))
