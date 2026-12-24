#!/usr/bin/env python3
# Rewrite an all-tapes certificate as a priced automaton in the format of claude/automata (wdfa.py, check_wdfa.py):
#   DFA on the bits of x (low first), an integer price >= 1 for each (state, bit), an end charge >= 0 for each state,
#   P(x) = prices along x + end charge,  claim P(F(x)) <= P(x) for every x.
# The DFA states are the reader states of the certificate (position clock, scanner layers, last cells).  The weights are
# shifted along the DFA by the shortest-path potentials of check C2, which leaves every P(x) unchanged and makes every
# price at least the scale and every end charge at least 0.
# With --check the result is handed to claude/automata/check_wdfa.py, a checker written earlier by another thread.
# usage: to_wdfa.py CERT.json OUT.json [--check]
import sys, json
import cert_check as cc
cert = json.load(open(sys.argv[1])); start = cert['start']; m = cert['window']; S = cert['scale']; M = cert['language_window']
cells = 'o01'
full = set(['^$'] + ['^' + c for c in cells] + [c + '$' for c in cells] + [a + c for a in cells for c in cells])
assert M == 2 and set(cert['coloured_windows']['2']) == full, 'only for a certificate on all tapes'
HL = max(M, m) - 1
Wtab = {(a, b): c for a, b, c in cert['weights']}
rinit, rstep, rname, comps = cc.make_reader(cert['reader'], start)
W = lambda d, h: Wtab[rname(d), h[-m:]]
def ltrans(st, c):
    nread, hin, din = st
    return (1, (hin + c)[-HL:], rstep(din, c)), W(din, hin + c) - S, False
order, edges = cc.explore((0, '^' * HL, rinit()), '01', ltrans)
index = {st: i for i, st in enumerate(order)}
ends = {i: W(din, hin + '$') for i, (nread, hin, din) in enumerate(order) if not nread or hin[-1] == '1'}
live = cc.live_set(len(order), edges, ends); assert len(live) == len(order)
low = cc.extreme(len(order), edges, live, -1)
n = len(order); dfa = [0] * (2 * n); price = [0] * (2 * n); end = [0] * n
for i, st in enumerate(order):
    for b, c in enumerate('01'):
        v, gain, _ = ltrans(st, c); j = index[v]
        dfa[2 * i + b] = j; price[2 * i + b] = gain + S - low[j] + low[i]
    if i in ends: end[i] = ends[i] + low[i]
assert min(price) >= S and min(end) >= 0
out = {'code': cert['machine'], 'g': 1, 'n': n, 'dfa': dfa, 'sol': price + end,
       'note': f"priced automaton from {sys.argv[1]}; P(x) >= {S} * width(x); state 0 is the start; an end charge is used only after a one or on the empty tape"}
json.dump(out, open(sys.argv[2], 'w'))
print(f"{sys.argv[1]}: priced automaton with {n} states, prices from {min(price)} to {max(price)}, end charges from {min(end)} to {max(end)}; written to {sys.argv[2]}")
if '--check' in sys.argv:
    sys.path.insert(0, '../../../automata'); sys.path.insert(0, '../../../machines')
    import check_wdfa
    print('check_wdfa.py:', 'VALID', check_wdfa.check(out['code'], 1, dfa, price, end))
