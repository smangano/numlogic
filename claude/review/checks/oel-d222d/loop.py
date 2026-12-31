"""D2.22d review: settle an open reader shape on a table. Alternate (a) Z3 chooses real charges >= 1, fees >= 0 meeting
every collected window comparison, (b) cycles.cpp (repeated words) and hunt.cpp look for an input that breaks them. If Z3 says no, no charges work.
Usage: loop.py TABLE d0 d1 d2 d3 d4 d5 OUT.json [seconds]"""
import json, subprocess, sys, time
from fractions import Fraction
from math import lcm
import z3
code = int(sys.argv[1]); dst = list(map(int, sys.argv[2:8])); out = sys.argv[8]; limit = float(sys.argv[9])
R = [((code//6**i % 6)//2, (code//6**i % 6) % 2) for i in range(6)]
def tick(x):
    q = y = 0
    for j in range(x.bit_length()+2):
        q, o = R[2*q + (x >> j & 1)]; y |= o << j
    return y >> 1
def count(x):
    a, v = 0, [0]*9
    while x: i = 2*a + (x & 1); v[i] += 1; a = dst[i]; x >>= 1
    v[6+a] += 1; return v
W = [z3.Real(f"w{i}") for i in range(9)]
S = z3.Solver(); S.add(*[w >= 1 for w in W[:6]], *[w >= 0 for w in W[6:]]); S.set("timeout", 60000)
used = []; seen = set(); words = set(); CS = 2
def add(x, ticks):
    v = [x]
    for _ in range(ticks+8): v.append(tick(v[-1]))
    c = [count(y) for y in v]
    for s in range(ticks+1):
        if v[s] in seen: continue
        seen.add(v[s]); alts = []; free = False
        for i in range(8):
            d = [a-b for a, b in zip(c[s+8], c[s+i])]
            if all(e <= 0 for e in d): free = True; break
            alts.append(tuple(d))
        if free: continue
        used.append(v[s]); S.add(z3.Or(*[z3.Sum([e*w for e, w in zip(d, W) if e]) <= 0 for d in set(alts)]))
for x in range(1, 400): add(x, 0)
start = time.time(); rnd = 0; lim = 16; secs = 1
while time.time()-start < limit:
    r = S.check()
    if r != z3.sat:
        print(dst, r, "round", rnd, "windows", len(used), "words", len(words), f"{time.time()-start:.0f}s", flush=True); break
    m = S.model(); q = [Fraction(str(m.eval(w, model_completion=True).as_fraction())) for w in W]
    L = lcm(*[f.denominator for f in q]); w = [int(f*L) for f in q]
    if max(w) > 10**7: w = [max(1, round(float(f)*10**6/float(max(q)))) for f in q]
    cyc = subprocess.run(["/tmp/cyc", str(code), "10", str(CS), *map(str, dst), *map(str, w[:6])], capture_output=True, text=True).stdout.split("\n")[1:]
    new = 0
    for l in cyc:
        f = l.split()
        if len(f) != 56 or f[0] in words: continue
        words.add(f[0]); new += 1; c = [list(map(int, f[2+6*i:8+6*i])) for i in range(9)]
        S.add(z3.Or(*[z3.Sum([(a-b)*W[k] for k, (a, b) in enumerate(zip(c[8], c[i])) if a != b] or [z3.RealVal(0)]) <= 0 for i in range(8)]))
    if new:
        rnd += 1
        if rnd % 10 == 0: print(dst, "round", rnd, "words", len(words), "windows", len(used), "charges", w, flush=True)
        continue
    if CS < 32: CS *= 2; continue
    found = subprocess.run(["/tmp/hunt", str(code), str(lim), str(secs), *map(str, dst), *map(str, w)], capture_output=True, text=True).stdout.split("\n")
    xs = [int(l.split()[1]) for l in found if l]
    if not xs:
        print(dst, "no violation at", lim, "bits,", secs, "s for", w, flush=True)
        if secs >= 60: print(dst, "open"); break
        secs *= 4; lim = min(27, lim+4); continue
    n = len(used)
    for x in xs[:25]: add(x, 0)
    for x in xs[:3]: add(x, 24)
    rnd += 1
    if rnd % 10 == 0: print(dst, "round", rnd, "windows", len(used), "charges", w, "bits", xs[0].bit_length(), flush=True)
    if len(used) == n: secs = min(60, secs*2)
json.dump({"table": code, "dest": dst, "windows": used, "words": sorted(words)}, open(out, "w"))
