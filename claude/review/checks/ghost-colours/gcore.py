# Annotated scanner (ghost colour per cell) in Python.  Cell symbols: '1' one, '.' plain zero, ':' marked zero.
# Rule V2: the zero written by state A reading a one (second half of a pair "11" -> "1:") is marked;
#          a marked zero read in state C stays marked; every other zero written is plain.
from ucore import T
def step(start, tape):
    """tape: string over '1', '.', ':' (low cell first, top cell is '1' or tape empty).  Returns next annotated tape."""
    q = start; out = []; i = 0; n = len(tape)
    while i < n or q != 'C':
        ch = tape[i] if i < n else '.'
        b = 1 if ch == '1' else 0
        q2, o = T[q, b]
        if o == 1: sym = '1'
        elif q == 'A': sym = ':'              # A read 1 -> wrote 0: marked
        else: sym = ':' if ch == ':' else '.'  # C read 0: keep its mark
        if i > 0: out.append(sym)
        q = q2; i += 1
    while out and out[-1] != '1': out.pop()
    return ''.join(out)
def pot(tape): return sum(2 if ch == '.' else 1 for ch in tape)
def orbit(start, tape, maxt=100000):
    seen = {}; orb = []
    while tape not in seen and len(orb) < maxt:
        seen[tape] = len(orb); orb.append(tape); tape = step(start, tape)
    return orb, seen.get(tape, None)
def estar(start, tape):
    """list of (tape, e*) along the orbit, e* = (max of potential from here on) - potential here"""
    orb, mu = orbit(start, tape)
    p = [pot(t) for t in orb]
    cyc = max(p[mu:])
    res = []; m = cyc
    for i in range(len(orb) - 1, -1, -1):
        if i < mu: m = max(m, p[i])
        res.append((orb[i], (max(m, p[i]) if i < mu else cyc) - p[i]))
    return res[::-1]
