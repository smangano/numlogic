# Reachable coloured tapes (hand rule) and their factors.
# Sample: the orbits of every seed of width <= N and of every stride-th structured seed of fam.txt.
# Writes fac_<START>.json: for each length m <= M the set of length-m windows of '^' + tape + '$' seen in the sample.
# usage: factors.py START N stride M
import sys, json
from gcore import step
start, N, stride, M = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
tapes = set()
def run(t):
    while t not in tapes:
        tapes.add(t); t = step(start, t)
for n in range(1, N + 1):
    for x in range(1 << (n - 1), 1 << n): run(bin(x)[2:][::-1].replace('0', '.'))
tapes.add(''); run(step(start, ''))
n0 = len(tapes)
for j, line in enumerate(open('fam.txt')):
    if j % stride == 0: run(line.strip())
fac = {m: set() for m in range(1, M + 1)}
for t in tapes:
    s = '^' + t + '$'
    for m in range(1, M + 1):
        for i in range(len(s) - m + 1): fac[m].add(s[i:i + m])
json.dump({str(m): sorted(v) for m, v in fac.items()}, open(f'fac_{start}.json', 'w'))
print(f"start {start}: {len(tapes)} reachable tapes ({n0} from seeds to width {N}); windows of length 1..{M}:", [len(fac[m]) for m in range(1, M + 1)])
