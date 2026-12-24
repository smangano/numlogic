#!/usr/bin/env python3
# Long real orbits against a certificate: for each seed, follow the orbit until it repeats and check on every tape that
# it lies in K, that E never rises and that E >= scale * width.  A certificate on all tapes is tested from the seed
# itself; one on tapes without seed zeros is tested after width-many ticks.  Everything is computed from the
# definitions in cert_check.py (tick, names_direct); no graph is used.
# usage: cert_orbits.py CERT.json SEEDFILE [stride]     (seed lines low cell first, '.' or '0' for zero)
import sys, json
import cert_check as cc
cert = json.load(open(sys.argv[1])); stride = int(sys.argv[3]) if len(sys.argv) > 3 else 1
start = cert['start']; M = cert['language_window']; m = cert['window']; S = cert['scale']
legal = cc.make_legal({k: [w for w in v if 'o' not in w] for k, v in cert['coloured_windows'].items()}, M)
Wtab = {(a, b): c for a, b, c in cert['weights']}
comps = cert['reader'].split('+')
def E(x):
    nm = cc.names_direct(x, start, comps); h = '^' * (m - 1); tot = 0
    for i, c in enumerate(x):
        tot += Wtab[nm[i], (h + c)[-m:]]; h = (h + c)[-(m - 1):]
    return tot + Wtab[nm[len(x)], (h + '$')[-m:]]
def in_K(x):
    h = '^' * (M - 1)
    for c in x:
        if not legal(h + c): return False
        h = (h + c)[-(M - 1):]
    return legal(h + '$')
everywhere = (M == 2 and len(cert['coloured_windows']['2']) == 16)     # the certificate is on all tapes
seeds = 0; tapes = 0; drops = 0; widest = 0; worst = 0
for j, line in enumerate(open(sys.argv[2])):
    if j % stride: continue
    x = line.strip().replace('.', '0').replace(':', '0')
    if not x: continue
    n = len(x); seeds += 1
    if not everywhere:
        for t in range(n): x = cc.tick(start, x)
    e0 = E(x); seen = set(); e = e0
    while x not in seen:
        seen.add(x); tapes += 1
        if not in_K(x): raise SystemExit(f'seed {j}: a tape after width-many ticks is outside K')
        if S * len(x) > e: raise SystemExit(f'seed {j}: E below the width')
        widest = max(widest, len(x))
        y = cc.tick(start, x); ey = E(y)
        if ey > e: raise SystemExit(f'seed {j}: E rises')
        if ey < e: drops += 1
        x, e = y, ey
print(f"{sys.argv[1]} on {sys.argv[2]}: {seeds} seeds, {tapes} tapes " + ("from the seed on" if everywhere else "after width-many ticks, all in K") +
      f"; E never rises (it drops on {drops} ticks) and is never below {S} * width; widest tape {widest}")
