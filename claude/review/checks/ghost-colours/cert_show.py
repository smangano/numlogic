#!/usr/bin/env python3
# Print a certificate as a table a person can read.  usage: cert_show.py CERT.json > cert.txt
import sys, json, collections
c = json.load(open(sys.argv[1])); S = c['scale']
print(f"machine {c['machine']} (scanner started in {c['start']}); reader {c['reader']}; window of {c['window']} cells; {len(c['weights'])} weights; scale {S}")
print("E(x) = sum over the cells of x, low cell first, of the weight of (reader state before the cell, the cell and the cells just below it),")
print("       plus the weight of (reader state after the top cell, the cells below the end, $).   ^ = below the low end, $ = above the top.")
print("reader state: " + ' / '.join({'run': 'length of the run of ones just below, mod ' + p[3:], 'clo': 'position mod ' + p[5:],
      'lay': p[3:] + ' scanners in series: how many have started, then their states'}[p[:3]] for p in c['reader'].split('+')))
print(f"Claims checked by cert_check.py: E(F x) <= E(x) and E(x) >= {S} * width(x) for every x.")
vals = collections.Counter(w for _, _, w in c['weights'])
print("how often each weight occurs: " + ', '.join(f"{v}: {n}" for v, n in sorted(vals.items())))
print(f"weights different from {S} (reader state, window written low cell first, weight):")
for nm, win, w in c['weights']:
    if w != S: print(f"  {nm:14s} {win:>8s} {w:5d}")
