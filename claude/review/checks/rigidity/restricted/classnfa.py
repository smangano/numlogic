"""Class automaton at cut k for pairmerge.cpp: n, then per class the next class for letters 2c+h (-1 = cannot give control c at parity h), then word and size per class."""
import sys, os
S=os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
sys.path.insert(0,S+'/pairs'); sys.path.insert(0,S+'/steer')
from steer import system, effect
from cols import classes
k=int(sys.argv[1]); names,nxt,_=system(k); cl=classes(k); n=len(names); out=[str(n)]
for x in range(n):
    q=names[x][0]; out.append(' '.join(str(nxt[x,h^(q!='A')] if effect(q,h)==c else -1) for c in (0,1) for h in (0,1)))
for x in range(n): out.append(f"{names[x]} {len(cl[names[x]])}")
open(f'cls_{k}.txt','w').write('\n'.join(out)+'\n')
