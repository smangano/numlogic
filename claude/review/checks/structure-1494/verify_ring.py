"""Rebuild the natural-number cycle from each dying parity word of ring.c and verify it with the plain scan.
Usage: python3 verify_ring.py LISTFILE PERIOD"""
import sys
from collections import Counter
from ringlib import load
cyc=load(sys.argv[1])
print("cycles by exact period:",dict(sorted(Counter(len(r) for r in cyc).items())))
out=sorted((len(r),max(z.bit_length() for z in r),min(z.bit_length() for z in r),''.join(str(z&1) for z in r),min(r)) for r in cyc)
for per,mx,mn,word,x in out:
    if per==int(sys.argv[2]): print(per,mn,mx,min(word[i:]+word[:i] for i in range(per)),hex(x))
