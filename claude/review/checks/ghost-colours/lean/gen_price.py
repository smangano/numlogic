#!/usr/bin/env python3
"""Write a Lean proof that a one-tick priced automaton never rises, so every orbit of the machine repeats.

usage: gen_price.py ../wdfa_40374.json OUT.lean

Input: a priced automaton in the format of claude/automata (code, n, dfa, sol = prices then end charges, g = 1).
The proof follows lean/SmallMachine315Price.lean (one tick instead of two).  For a scanner state q, a state a of the
automaton on the unread input and a state r of the automaton on the output written so far, `credit q a r` bounds
    (price from r of the raw scan from q)  -  (price from a of the unread input),
shifted by a constant `offset` so that it is a natural number.  The credits are found here by value iteration and
checked in Lean on every joint state that occurs.

Two encodings are chosen for the kernel.  The automaton tables are packed into natural numbers.  The credit table is a
binary search tree from the key q*n + a to the list of (r, credit) that occur with it, and the check walks those lists,
so the kernel does work only for joint states that occur.

End charges.  In the input file the end charge of a state entered by a zero is 0 and is never used, because a canonical
word ends in a one.  The Lean proof prices raw output, which may carry zeros above its top one, so those unused end
charges are raised here until  fin r <= pay r 0 + fin (pnext r 0)  holds everywhere.  P(x) is the same for every x.
"""
import sys, json
src, dst = sys.argv[1], sys.argv[2]
w = json.load(open(src)); code = w['code']; N = w['n']; dfa = w['dfa']; pr = w['sol'][:2 * N]; fin = list(w['sol'][2 * N:])
assert w['g'] == 1 and len(w['sol']) == 3 * N and min(pr) >= 1 and min(fin) >= 0
old_fin = list(fin)
# the scanner exactly as lean/SmallMachineSlow.lean decodes it
def row(q, b): return code // 6 ** (2 * q + b) % 6
def nxt(q, b): return row(q, b) // 2
def out(q, b): return row(q, b) % 2
def flush(q): return out(q, 0) + 2 * out(nxt(q, 0), 0)
assert all(flush(q) == out(q, 0) + 2 * flush(nxt(q, 0)) for q in range(3)), 'Flushes fails'
def scan(q, x): return flush(q) if x == 0 else out(q, x & 1) + 2 * scan(nxt(q, x & 1), x >> 1)
def tick(x): return scan(0, x) // 2
# pad the unused end charges
into = {s: set() for s in range(N)}
for a in range(N):
    for b in (0, 1): into[dfa[2 * a + b]].add(b)
assert not into[0], 'the start state is entered again'
assert all(len(v) == 1 for s, v in into.items() if s), 'a state is entered by both bits or by none'
assert all(fin[s] == 0 for s in range(N) if into[s] == {0}), 'an end charge on a state entered by a zero'
changed = True
while changed:
    changed = False
    for r in range(N):
        s = dfa[2 * r]
        if fin[r] - pr[2 * r] > fin[s]: fin[s] = fin[r] - pr[2 * r]; changed = True
assert all(fin[r] <= pr[2 * r] + fin[dfa[2 * r]] for r in range(N))
def price(a, x, f=None):
    f = fin if f is None else f
    return f[a] if x == 0 else pr[2 * a + (x & 1)] + price(dfa[2 * a + (x & 1)], x >> 1, f)
assert all(price(0, x) == price(0, x, old_fin) for x in range(1 << 14)), 'padding changed P'
assert all(price(0, tick(x)) <= price(0, x) for x in range(1 << 14)), 'the price rises below 2^14'
# joint states and credits
def succ(u, b):
    q, a, r = u; z = out(q, b)
    return (nxt(q, b), dfa[2 * a + b], dfa[2 * r + z]), z
starts = {b0: (nxt(0, b0), dfa[b0], 0) for b0 in (0, 1)}
nodes = set(); todo = list(starts.values())
while todo:
    u = todo.pop()
    if u in nodes: continue
    nodes.add(u); todo += [succ(u, 0)[0], succ(u, 1)[0]]
c = {u: price(u[2], scan(u[0], 1)) - pr[2 * u[1] + 1] - fin[dfa[2 * u[1] + 1]] for u in nodes}
for rnd in range(len(nodes) + 3):
    changed = False
    for u in nodes:
        q, a, r = u
        for b in (0, 1):
            v, z = succ(u, b); val = pr[2 * r + z] - pr[2 * a + b] + c[v]
            if val > c[u]: c[u] = val; changed = True
    if not changed: break
assert not changed, 'the credits do not converge: the certificate fails on raw output'
for b0, u in starts.items(): assert c[u] <= pr[b0], ('the first bit does not cover the credit', b0, c[u], pr[b0])
for u in nodes:                                           # the lemma itself, on short inputs
    q, a, r = u
    for x in range(1, 1 << 9): assert price(r, scan(q, x)) <= price(a, x) + c[u]
K = max(0, -min(c.values())); rows = {}
for (q, a, r), v in sorted(c.items()): rows.setdefault(q * N + a, []).append((r, v + K))
BIG = 100000; assert max(v for row in rows.values() for _, v in row) < BIG
def pack(vals):
    wd = max(1, max(vals).bit_length()); return wd, sum(v << (wd * i) for i, v in enumerate(vals))
wS, tS = pack(dfa); wP, tP = pack(pr); wF, tF = pack(fin)
items = sorted(rows.items())
def tree(it, ind):
    if len(it) == 1: return f".leaf {it[0][0]} [" + ', '.join(f"({r}, {v})" for r, v in it[0][1]) + "]"
    mid = len(it) // 2; sp = '\n' + ' ' * ind
    return f".node {it[mid][0]}{sp}({tree(it[:mid], ind + 1)}){sp}({tree(it[mid:], ind + 1)})"
CHUNK = 64; chunks = []; lo = 0; i = 0                # automaton states per kernel check
while lo < N:
    ln = min(CHUNK, N - lo)
    chunks.append(f"theorem ok_{i} : allBelow (fun j => colCheck ({lo} + j)) {ln} = true := by decide +kernel\n"
                  f"theorem upto_{i + 1} : ∀ n, n < {lo + ln} → colCheck n = true := extend {lo} {ln} {lo + ln} rfl upto_{i} ok_{i}")
    lo += ln; i += 1
T = open(__file__.rsplit('/', 1)[0] + '/template.lean').read() if '/' in __file__ else open('template.lean').read()
for key, val in {'@@CODE@@': code, '@@N@@': N, '@@WS@@': wS, '@@TS@@': tS, '@@WP@@': wP, '@@TP@@': tP, '@@WF@@': wF, '@@TF@@': tF,
                 '@@TREE@@': tree(items, 2), '@@OFFSET@@': K, '@@BIG@@': BIG, '@@NODES@@': len(nodes), '@@SRC@@': src.rsplit('/', 1)[-1],
                 '@@PMIN@@': min(pr), '@@PMAX@@': max(pr), '@@FMAX@@': max(old_fin),
                 '@@CHUNK@@': CHUNK, '@@CHUNKS@@': '\n\n'.join(chunks), '@@LAST@@': f'upto_{i}'}.items():
    T = T.replace(key, str(val))
assert '@@' not in T
open(dst, 'w').write(T)
print(f"machine {code}: {N} states, {len(nodes)} joint states, credits from {min(c.values())} to {max(c.values())}, offset {K}, "
      f"end charges raised on {sum(1 for i in range(N) if fin[i] != old_fin[i])} states (largest {max(fin)}); written to {dst}")
