"""Machine 14247 as string rewriting systems for termination provers.

Table (state, bit) -> (next, output): A0->B1 A1->C0 B0->C1 B1->C1 C0->C0 C1->A1.
A tick scans from A, low cell first, through the zero tail until the quiet
state C, and drops the first output.  Words are written low cell first.

Encodings
  seq   sequential.  One token: a head A/B/C moving right, at the end marker
        it becomes a return letter that reads the word high cell first through
        the trie of the eight cycle numbers, and at the left marker L it starts
        the next tick only when the word is not on a cycle.  The system
        terminates on a configuration exactly when the orbit enters
        C = {0, 1, 15, 29, 58, 117, 30, 59}.
  pipe  pipelined.  L starts the next tick as soon as the low cell is settled.
        Never terminates; used for relative questions (which rules fire
        finitely often).

Usage: srs_14247.py test | seq [ari|srs] | pipe STRICT... [ari|srs]
"""
import sys, random
sys.path.insert(0, __file__.rsplit('/claude/', 1)[0])
from claude.machines.show import dec, step
N = 3
T = dec(14247, N)
ST = 'ABC'
CYC = [0, 1, 15, 29, 58, 117, 30, 59]

def F(x): return step(T, N, x)

def low(x):
    return format(x, 'b')[::-1] if x else ''

def head_rules():
    R = []
    for q in range(N):
        for b in range(2):
            q2, o = T[q, b]
            R.append(((ST[q], str(b)), (str(o), ST[q2]), f'head {ST[q]}{b}'))
    return R

def end_rules(done):
    """done: what the quiet head C becomes at the end marker."""
    R = []
    for q in range(N):
        q2, o = T[q, 0]
        if ST[q] == 'C':
            R.append((('C', '$'), tuple(done) + ('$',), 'end C'))
        else:
            R.append(((ST[q], '$'), (str(o), ST[q2], '$'), f'end {ST[q]}'))
    return R

def trie():
    """States of the reader of high-first cycle words.  z = only zeros so far."""
    words = sorted({low(c)[::-1] for c in CYC})
    nodes = {''}
    for w in words:
        for i in range(1, len(w) + 1): nodes.add(w[:i])
    name = {n: ('Rz' if n == '' else 'R' + n) for n in nodes}
    acc = set(words)
    return nodes, name, acc

def seq():
    nodes, name, acc = trie()
    R = head_rules() + end_rules([name['']])
    for n in sorted(nodes):
        for b in '01':
            m = n if (n == '' and b == '0') else n + b
            tgt = name[m] if m in nodes else 'RN'
            R.append(((b, name[n]), (tgt, b), f'return {name[n]} {b}'))
        if n not in acc:
            R.append((('L', name[n]), ('L', 'T'), f'go {name[n]}'))
    for b in '01':
        R.append(((b, 'RN'), ('RN', b), f'return RN {b}'))
    R.append((('L', 'RN'), ('L', 'T'), 'go RN'))
    for b in range(2):
        q2, o = T[0, b]
        R.append((('T', str(b)), (ST[q2],), f'tick {b}'))
    return R

def pipe():
    R = head_rules() + end_rules([])
    for b in range(2):
        q2, o = T[0, b]
        R.append((('L', str(b)), ('L', ST[q2]), f'tick {b}'))
    q2, o = T[0, 0]
    R.append((('L', '$'), ('L', ST[q2], '$'), 'tick empty'))
    return R

def rewrite(R, w, limit=10**7, count=None):
    """Leftmost rewriting to normal form.  Returns the word, or None at the limit."""
    w = list(w); n = 0
    while n < limit:
        for i in range(len(w)):
            for l, r, nm in R:
                if tuple(w[i:i + len(l)]) == l:
                    w[i:i + len(l)] = r; n += 1
                    if count is not None: count[nm] = count.get(nm, 0) + 1
                    break
            else: continue
            break
        else: return w
    return None

def emit(R, strict=None, fmt='ari'):
    """strict=None: plain termination.  Otherwise the set of rule names that
    are strict; all others are relative (cost 0)."""
    letters = sorted({x for l, r, _ in R for x in l + r})
    out = []
    if fmt == 'ari':
        out.append('(format SRS)')
        for a in letters: out.append(f'(fun {a})')
        for l, r, nm in R:
            rel = strict is not None and nm not in strict
            out.append(f"(rule ({' '.join(l)}) ({' '.join(r)}){' :cost 0' if rel else ''})")
    else:
        rs = []
        for l, r, nm in R:
            rel = strict is not None and nm not in strict
            rs.append(f"{' '.join(l)} {'->=' if rel else '->'} {' '.join(r)}")
        out.append('(RULES\n  ' + ' ,\n  '.join(rs) + '\n)')
    return '\n'.join(out) + '\n'

def test():
    rng = random.Random(1)
    S, P = seq(), pipe()
    xs = list(range(0, 600)) + [rng.randrange(1 << rng.randrange(1, 22)) for _ in range(300)]
    for x in xs:
        # exact time to C
        t = 0; y = x
        while y not in CYC: y = F(y); t += 1
        cnt = {}
        nf = rewrite(S, ['L', 'Rz'] + list(low(x)) + ['$'], count=cnt) if False else \
             rewrite(S, ['L'] + list(low(x)) + ['Rz', '$'], count=cnt)
        assert nf is not None
        ticks = cnt.get('tick 0', 0) + cnt.get('tick 1', 0)
        assert ticks == t, (x, ticks, t)
        body = ''.join(c for c in nf if c in '01').rstrip('0')
        assert body == low(y), (x, nf, y)
        # one pipelined tick, run to quiescence with a tick-free rule set
        Q = [r for r in P if not r[2].startswith('tick')]
        b = low(x)
        if b:
            q2, o = T[0, int(b[0])]; w = ['L', ST[q2]] + list(b[1:]) + ['$']
        else:
            q2, o = T[0, 0]; w = ['L', ST[q2], '$']
        nf = rewrite(Q, w)
        assert ''.join(c for c in nf if c in '01').rstrip('0') == low(F(x)), (x, nf)
    print('ok', len(xs), 'inputs; seq rules', len(S), 'pipe rules', len(P))

if __name__ == '__main__':
    a = sys.argv[1:]
    fmt = a.pop() if a and a[-1] in ('ari', 'srs') else 'ari'
    if a[0] == 'test': test()
    elif a[0] == 'seq': sys.stdout.write(emit(seq(), None, fmt))
    elif a[0] == 'pipe': sys.stdout.write(emit(pipe(), set(' '.join(a[1:]).split(',')) if len(a) > 1 else None, fmt))
