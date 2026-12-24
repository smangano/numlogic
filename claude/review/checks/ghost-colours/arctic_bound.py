# SAT search for a max-plus (arctic) WIDTH POTENTIAL of the pair scanner, with optional ghost colours chosen by the solver.
#
# Rewriting form of a tick (low cell first):  L x1 x2 ... xn $ ;  a head letter A, B or C travels through the tape.
#   head   q x -> y q'      y = output cell (bit and new colour), q' = next state
#   end    A$ -> yB$,  B$ -> yC$,  C$ -> $        (the two cells a tick can add above the top)
#   trim   z$ -> $          for every zero letter z
#   tick   L x -> L q       q = state after the start state reads x (the cell and its output disappear)
#          L $ -> L q $     the same on the empty tape
# Certificate: D x D matrices over {-inf, 0..c} for every letter, a row vector for L, a column vector for $, such that
#   (1) every rule is weakly decreasing (left side >= right side in every entry), and
#   (2) entry [0][0] of every tape letter is >= 1 and of every head letter is finite.
# Then the value Phi(L w $) never rises along a run and Phi >= number of cells, so every orbit is bounded.
# Option --unit u (default 1): count in units of u cells.  States 0..u-1 form a clock: every tape letter leads from state i to
#   state i+1 with a finite weight, and from state u-1 back to state 0 with weight >= 1; head letters keep the clock state.
#   Then Phi >= floor(cells / u) - const, which is enough for boundedness and lets the entries stay small.
# usage: arctic_bound.py START K D c [RULE|free] [--unit u] [--table name] [--save file]
import sys, time, json
from pysat.solvers import Cadical153
# ---- order encoding of arctic quantities (same scheme as claude/review/checks/arctic_sat_13814.py)
class Enc:
    def __init__(self):
        self.n = 0; self.cl = []
        self.T = self.new(); self.cl.append([self.T])
    def new(self):
        self.n += 1; return self.n
    def add(self, c): self.cl.append(c)
class Q:
    """An arctic quantity: ge[t] is a literal for 'value >= t' (t=0 means finite); beyond ub it is false."""
    __slots__ = ("ge",)
    def __init__(self, ge): self.ge = ge
    @property
    def ub(self): return len(self.ge) - 1
    def lit(self, t, enc): return self.ge[t] if 0 <= t <= self.ub else -enc.T
def entry(enc, c):
    ge = [enc.new() for _ in range(c + 1)]
    for t in range(c): enc.add([-ge[t + 1], ge[t]])
    return Q(ge)
def combine(enc, pairs, lower):
    """max over (Y,Z) in pairs of Y+Z.  lower=True: result literal implies the truth; False: truth implies literal."""
    ub = max(y.ub + z.ub for y, z in pairs)
    ge = [enc.new() for _ in range(ub + 1)]
    for t in range(ub): enc.add([-ge[t + 1], ge[t]])
    for t in range(ub + 1):
        if lower:
            sels = []
            for y, z in pairs:
                for a in range(max(0, t - z.ub), min(y.ub, t) + 1):
                    s = enc.new(); enc.add([-s, y.ge[a]]); enc.add([-s, z.ge[t - a]]); sels.append(s)
            enc.add([-ge[t]] + sels)
        else:
            for y, z in pairs:
                for a in range(max(0, t - z.ub), min(y.ub, t) + 1):
                    enc.add([-y.ge[a], -z.ge[t - a], ge[t]])
    return Q(ge)
def geq(enc, lhs, rhs, guard=None, strict=False):
    """lhs (lower form) >= rhs (upper form); strict: lhs >= rhs+1 wherever rhs is finite."""
    for t in range(rhs.ub + 1):
        cl = [-rhs.ge[t], lhs.lit(t + (1 if strict else 0), enc)]
        if guard is not None: cl = [-guard] + cl
        enc.add(cl)
args = sys.argv[1:]; save = None
if '--save' in args: i = args.index('--save'); save = args[i + 1]; del args[i:i + 2]
unit = 1
if '--unit' in args: i = args.index('--unit'); unit = int(args[i + 1]); del args[i:i + 2]
table = 'pair'
if '--table' in args: i = args.index('--table'); table = args[i + 1]; del args[i:i + 2]
start, K, D, c = args[0], int(args[1]), int(args[2]), int(args[3]); RULE = args[4] if len(args) > 4 else ('0' * 6 if K == 1 else 'free')
TABLES = {'pair':  {('A',0):('B',1), ('A',1):('C',0), ('B',0):('C',1), ('B',1):('B',1), ('C',0):('C',0), ('C',1):('A',1)},
          '13814': {('A',0):('B',0), ('A',1):('C',0), ('B',0):('C',1), ('B',1):('B',1), ('C',0):('C',0), ('C',1):('A',1)},
          'shift': {(q,b):('C',b) for q in 'ABC' for b in (0,1)},                       # control: F(x) = x >> 1
          'grow2': {('A',0):('B',1), ('A',1):('A',1), ('B',0):('C',1), ('B',1):('B',1), ('C',0):('C',0), ('C',1):('C',1)},   # control: 1^n -> 1^(n+1) from A, unbounded
          'grow':  {('A',0):('C',1), ('A',1):('A',1), ('B',0):('C',0), ('B',1):('B',1), ('C',0):('C',0), ('C',1):('C',1)}}  # control: A copies ones and appends a one; unbounded from A
T = TABLES[table]
LET = [(b, col) for b in (0, 1) for col in range(K)]
enc = Enc()
M = {x: [[entry(enc, c) for k in range(D)] for r in range(D)] for x in LET + list('ABC')}
U = [entry(enc, c) for k in range(D)]; V = [entry(enc, c) for k in range(D)]
assert D >= unit
for x in LET:
    for i in range(unit): enc.add([M[x][i][(i + 1) % unit].ge[1 if i == unit - 1 else 0]])
for q in 'ABC':
    for i in range(unit): enc.add([M[q][i][i].ge[0]])
enc.add([U[0].ge[0]])
for i in range(unit): enc.add([V[i].ge[0]])
def mm(Aa, Bb, lower): return [[combine(enc, [(Aa[r][j], Bb[j][k]) for j in range(D)], lower) for k in range(D)] for r in range(D)]
def rm(u, Aa, lower): return [combine(enc, [(u[j], Aa[j][k]) for j in range(D)], lower) for k in range(D)]
def mv(Aa, v, lower): return [combine(enc, [(Aa[r][j], v[j]) for j in range(D)], lower) for r in range(D)]
def dot(u, v, lower): return combine(enc, [(u[j], v[j]) for j in range(D)], lower)
# colour rule: sel[q,b,col][c2] true iff the cell written by state q on (b, col) gets colour c2
sel = {}
for q in 'ABC':
    for b in (0, 1):
        for col in range(K):
            if RULE == 'free':
                vs = [enc.new() for _ in range(K)]; enc.add(vs)
                for i in range(K):
                    for j in range(i + 1, K): enc.add([-vs[i], -vs[j]])
            else:
                c2 = int(RULE[('ABC'.index(q) * 2 + b) * K + col]); vs = [enc.T if i == c2 else -enc.T for i in range(K)]
            sel[q, b, col] = vs
for q in 'ABC':
    for (b, col) in LET:
        q2, o = T[q, b]
        lhs = mm(M[q], M[(b, col)], True)
        for c2 in range(K):
            if sel[q, b, col][c2] == -enc.T: continue
            rhs = mm(M[(o, c2)], M[q2], False)
            for a in range(D):
                for d in range(D): geq(enc, lhs[a][d], rhs[a][d], guard=sel[q, b, col][c2])
assert T['C', 0] == ('C', 0)
for q in 'AB':                                     # end rules that add a cell: q$ -> y q2 $
    q2, o = T[q, 0]; lhs = mv(M[q], V, True)
    for c2 in range(K):
        if sel[q, 0, 0][c2] == -enc.T: continue
        rhs = mv(M[(o, c2)], mv(M[q2], V, False), False)
        for a in range(D): geq(enc, lhs[a], rhs[a], guard=sel[q, 0, 0][c2])
lhs = mv(M['C'], V, True)
for a in range(D): geq(enc, lhs[a], V[a])
for col in range(K):                               # trim
    lhs = mv(M[(0, col)], V, True)
    for a in range(D): geq(enc, lhs[a], V[a])
for (b, col) in LET:                               # tick
    lhs = rm(U, M[(b, col)], True); rhs = rm(U, M[T[start, b][0]], False)
    for a in range(D): geq(enc, lhs[a], rhs[a])
geq(enc, dot(U, V, True), dot(rm(U, M[T[start, 0][0]], False), V, False))
t0 = time.time(); sol = Cadical153(bootstrap_with=enc.cl); ok = sol.solve(); dt = time.time() - t0
print(f"table {table} start {start} colours {K} rule {RULE} unit {unit} D={D} entries to {c}: {'SAT' if ok else 'unsat'} ({dt:.1f}s, {enc.n} vars, {len(enc.cl)} clauses)", flush=True)
if ok:
    model = set(l for l in sol.get_model() if l > 0)
    def val(q):
        v = None
        for t, l in enumerate(q.ge):
            if l in model: v = t
            else: break
        return v
    rule = ''.join(str(next(i for i in range(K) if (sel[q, b, col][i] in model))) for q in 'ABC' for b in (0, 1) for col in range(K))
    out = {"start": start, "K": K, "D": D, "rule": rule,
           "M": {(x if isinstance(x, str) else "%d%d" % x): [[val(M[x][r][k]) for k in range(D)] for r in range(D)] for x in M},
           "u": [val(U[k]) for k in range(D)], "v": [val(V[k]) for k in range(D)]}
    try: print(json.dumps(out))
    except BrokenPipeError: pass
    if save: json.dump(out, open(save, 'w')); print("saved", save)
