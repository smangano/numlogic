#!/usr/bin/env python3
# Mutation test of cert_check.py: a damaged certificate must be rejected, unless the damage leaves a valid certificate
# (a weight with slack can move by one and stay valid; the brute force inside the checker guards those acceptances).
# usage: cert_mutate.py CERT.json [trials]
# Kinds: one weight raised or lowered by 1.  For a certificate on a restricted language also: one window removed from the
# language, and one unlisted processed window added.  On a language of all tapes the two window kinds do not apply.
import sys, json, copy, random, itertools
import cert_check as cc
cert = json.load(open(sys.argv[1])); trials = int(sys.argv[2]) if len(sys.argv) > 2 else 40
random.seed(1)
def verdict(c):
    try: cc.check(c, 12, out=lambda *a: None); return 'accepted'
    except cc.Fail as e: return str(e).split(':')[0]
def report(kind, d): print(f"{sys.argv[1]}: {kind}: " + ', '.join(f"{v} x {k}" for k, v in sorted(d.items())), flush=True)
for kind, step in (('one weight + 1', 1), ('one weight - 1', -1)):
    d = {}
    for t in range(trials):
        c = copy.deepcopy(cert); i = random.randrange(len(c['weights'])); c['weights'][i][2] += step
        v = verdict(c); d[v] = d.get(v, 0) + 1
    report(kind, d)
L = str(cert['language_window']); have = set(cert['coloured_windows'][L])
absent = [w for w in map(''.join, itertools.product('01', repeat=int(L))) if w not in have]
if not absent:
    print(f"{sys.argv[1]}: the language is all tapes, so the window mutations do not apply", flush=True)
else:
    d = {}
    for t in range(min(trials, 20)):
        c = copy.deepcopy(cert); ws = c['coloured_windows'][L]; ws.pop(random.randrange(len(ws)))
        v = verdict(c); d[v] = d.get(v, 0) + 1
    report('one window removed', d)
    d = {}
    for t in range(min(trials, 20)):
        c = copy.deepcopy(cert); c['coloured_windows'][L].append(random.choice(absent))
        v = verdict(c); d[v] = d.get(v, 0) + 1
    report('one processed window added', d)
