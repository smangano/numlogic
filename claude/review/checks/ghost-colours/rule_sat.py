# SAT search for a ghost colouring rule.
# Unknown: rule G[q][b][colour] -> colour written with the output bit (K colours), and which (bit, colour) cells are heavy.
# Potential: number of cells + number of heavy cells.  Seeds and padding have colour 0.
# Constraint: on every sampled orbit, the potential never exceeds its running minimum by more than R.
# usage: rule_sat.py START K R seedfile [maxwidth_exhaustive] [--onesfree]
import sys, time, json
from pysat.solvers import Cadical153
from ucore import T
start = sys.argv[1]; K = int(sys.argv[2]); R = int(sys.argv[3]); seedfile = sys.argv[4]
NEX = int(sys.argv[5]) if len(sys.argv) > 5 and not sys.argv[5].startswith('--') else 0
onesfree = '--onesfree' in sys.argv     # ones always cost 1
nv = 0
def new():
    global nv; nv += 1; return nv
cl = []
Q = 'ABC'
G = {(q, b, c): [new() for _ in range(K)] for q in Q for b in (0, 1) for c in range(K)}
HV = {(b, c): new() for b in (0, 1) for c in range(K)}
for key, vs in G.items():
    cl.append(vs[:])
    for i in range(K):
        for j in range(i + 1, K): cl.append([-vs[i], -vs[j]])
if onesfree:
    for c in range(K): cl.append([-HV[(1, c)]])
TRUE = new(); cl.append([TRUE])
def run(seed):
    """plain simulation: list of ticks; each tick = (bits, read states, list of (next position -> source))"""
    bits = [1 if ch == '1' else 0 for ch in seed]
    seen = {}; ticks = []
    while tuple(bits) not in seen:
        seen[tuple(bits)] = len(ticks)
        q = start; out = []; src = []; i = 0; n = len(bits)
        while i < n or q != 'C':
            b = bits[i] if i < n else 0
            q2, o = T[q, b]
            if i > 0: out.append(o); src.append((q, b, i if i < n else None))
            q = q2; i += 1
        while out and out[-1] == 0: out.pop(); src.pop()
        ticks.append((bits, src))
        bits = out
    return ticks, seen[tuple(bits)]
def add_orbit(seed):
    ticks, mu = run(seed)
    cols = [[TRUE] + [-TRUE] * (K - 1) for _ in ticks[0][0]]      # seed: colour 0
    a_prev_min = None
    Vmax = max(2 * len(t[0]) for t in ticks) + 1
    for t, (bits, src) in enumerate(ticks):
        n = len(bits)
        # heavy indicators
        hv = []
        for i in range(n):
            h = new(); hv.append(h)
            for c in range(K):
                cl.append([-cols[i][c], -HV[(bits[i], c)], h]); cl.append([-cols[i][c], HV[(bits[i], c)], -h])
        # sequential counter, both directions: cnt[j] <=> at least j heavy cells
        prev = []          # prev[j-1] for j = 1..i
        for i in range(n):
            cur = []
            for j in range(1, i + 2):
                v = new(); cur.append(v)
                a = prev[j-1] if j - 1 < len(prev) else None          # c[i-1][j]
                bb = (prev[j-2] if j >= 2 else TRUE) if (j - 2 < len(prev)) else None   # c[i-1][j-1]
                if a is not None: cl.append([-a, v])
                if bb is not None: cl.append([-hv[i], -bb, v])
                cl.append([-v] + ([a] if a is not None else []) + [hv[i]])
                cl.append([-v] + ([a] if a is not None else []) + ([bb] if bb is not None else []))
            prev = cur
        cnt = prev
        def a_ge(v):     # literal for  Phi_t >= v
            if v <= n: return TRUE
            j = v - n
            return cnt[j-1] if j <= len(cnt) else -TRUE
        if a_prev_min is not None:
            for v in range(1, Vmax + 1):
                # Phi_t >= v + R + 1  ->  runmin >= v + 1 ... i.e. Phi_t <= runmin + R
                lt = a_ge(v + R + 1); lm = a_prev_min[v + 1] if v + 1 <= Vmax else -TRUE
                if lt == -TRUE or lm == TRUE: continue
                cl.append([-lt, lm])
        # update running minimum: m[v] <=> prevmin[v] and a_ge(v)
        m = {}
        for v in range(1, Vmax + 2):
            av = a_ge(v)
            if a_prev_min is None: m[v] = av
            else:
                pm = a_prev_min[v]
                if pm == -TRUE or av == -TRUE: m[v] = -TRUE
                elif pm == TRUE: m[v] = av
                elif av == TRUE: m[v] = pm
                else:
                    x = new(); m[v] = x; cl.append([-x, pm]); cl.append([-x, av]); cl.append([x, -pm, -av])
        a_prev_min = m
        # colours of the next tape
        if t + 1 < len(ticks):
            nxt = []
            for (q, b, i) in src:
                vs = [new() for _ in range(K)]
                cl.append(vs[:])
                for x in range(K):
                    for y in range(x + 1, K): cl.append([-vs[x], -vs[y]])
                if i is None:   # padding cell, colour 0
                    for c2 in range(K): cl.append([-G[(q, b, 0)][c2], vs[c2]])
                else:
                    for c in range(K):
                        for c2 in range(K): cl.append([-cols[i][c], -G[(q, b, c)][c2], vs[c2]])
                nxt.append(vs)
            cols = nxt
seeds = [l.strip() for l in open(seedfile) if l.strip()]
for n in range(1, NEX + 1):
    for x in range(1 << (n-1), 1 << n): seeds.append(bin(x)[2:][::-1].replace('0', '.'))
t0 = time.time()
for s in seeds: add_orbit(s)
print(f"start {start} K={K} R={R}: {len(seeds)} orbits, {nv} vars, {len(cl)} clauses, built in {time.time()-t0:.1f}s", flush=True)
sol = Cadical153(bootstrap_with=cl)
t0 = time.time(); ok = sol.solve()
print("SAT" if ok else "UNSAT", f"in {time.time()-t0:.1f}s", flush=True)
if ok:
    mod = set(v for v in sol.get_model() if v > 0)
    rule = ''.join(str(next(c2 for c2 in range(K) if G[(q, b, c)][c2] in mod)) for q in Q for b in (0, 1) for c in range(K))
    wts = ''.join('2' if HV[(b, c)] in mod else '1' for b in (0, 1) for c in range(K))
    print("rule", rule, "weights", wts)
    for q in Q:
        for b in (0, 1):
            print(f"   state {q} reads {b} (writes {T[q,b][1]}):", ' '.join(f"colour {c}->{rule[(Q.index(q)*2+b)*K+c]}" for c in range(K)))
    print("   heavy:", [(b, c) for b in (0, 1) for c in range(K) if HV[(b, c)] in mod])
