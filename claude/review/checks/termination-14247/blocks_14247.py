"""14247 as a block substitution, and the rewriting systems built on it.

G reads a word low cell first with the prefix code {0, 11, 100, 101} and
writes 0, 10, 111, 111.  An incomplete last block is padded with zeros.
Then F(2y+1) = G(y) and F(4y) = F(4y+2) = 2 G(y) + 1.

Usage: blocks_14247.py test | pipe [STRICT,..] | seq [DROP,..]    (old .srs format)
Rule names: g0 g11 g100 g101 pad1 pad10 stop z0 z1 zL zC t1 t00 t01 t0e te
"""
import sys, random
sys.path.insert(0, __file__.rsplit('/claude/', 1)[0])
from srs_14247 import F, low, CYC, trie, rewrite

CODE = {'0': '0', '11': '10', '100': '111', '101': '111'}

def G(w):
    out = ''; i = 0
    while i < len(w):
        for k in (1, 2, 3):
            blk = (w[i:i + k] + '00')[:k] if i + k > len(w) else w[i:i + k]
            if blk in CODE:
                out += CODE[blk]; i += k; break
    return out

def val(w): return int(w[::-1], 2) if w else 0

def Fb(x):
    w = low(x)
    if x & 1: return val(G(w[1:]))
    return val('1' + G(w[2:]))

def body(done):
    R = [(('C',) + tuple(k), tuple(v) + ('C',), 'g' + k) for k, v in CODE.items()]
    R += [(('C', '1', 'E'), ('1', '1', '1', 'C', 'E'), 'pad1'),
          (('C', '1', '0', 'E'), ('1', '1', '1', 'C', 'E'), 'pad10'),
          (('C', 'E'), tuple(done) + ('E',), 'stop')]
    return R

def ticks(L, H):
    """L: left context that allows a tick.  H: what it leaves in front of the head."""
    return [(L + ('1',), H + ('C',), 't1'),
            (L + ('0', '0'), H + ('1', 'C'), 't00'),
            (L + ('0', '1'), H + ('1', 'C'), 't01'),
            (L + ('0', 'E'), H + ('1', 'C', 'E'), 't0e'),
            (L + ('E',), H + ('1', 'C', 'E'), 'te')]

def pipe(clean=True):
    """clean: the head leaves an eraser Z at the end marker that removes high
    zeros, so that g100 never fires on a 1 followed only by zeros.  Without it
    the cycle through 15 carries a high zero and uses pad10 and g100."""
    if not clean: return body([]) + ticks(('L',), ('L',))
    Z = [(('0', 'Z'), ('Z',), 'z0'), (('1', 'Z'), ('1',), 'z1'),
         (('L', 'Z'), ('L',), 'zL'), (('C', 'Z'), ('C',), 'zC')]
    return body(['Z']) + Z + ticks(('L',), ('L',))

def seq():
    nodes, name, acc = trie()
    R = body([name['']])
    for n in sorted(nodes) + ['N']:
        nm = 'RN' if n == 'N' else name[n]
        for b in '01':
            if n == 'N': tgt = 'RN'
            else:
                m = n if (n == '' and b == '0') else n + b
                tgt = name[m] if m in nodes else 'RN'
            R.append(((b, nm), (tgt, b), f'ret {nm} {b}'))
        if n not in acc:
            R.append((('L', nm), ('L', 'T'), f'go {nm}'))
    return R + ticks(('T',), ())

def emit(R, strict=None, drop=()):
    rs = []
    for l, r, nm in R:
        if nm in drop: continue
        rel = strict is not None and nm not in strict
        rs.append(f"{' '.join(l)} {'->=' if rel else '->'} {' '.join(r)}")
    return '(RULES\n  ' + ' ,\n  '.join(rs) + '\n)\n'

def test():
    rng = random.Random(2)
    for x in range(1 << 14):
        assert Fb(x) == F(x), x
        # the same as "erase the low cell (two if it is 0), apply G, shift"
        if x & 1: assert F(x) == val(G(low(x & ~1))) >> 1
        else: assert F(x) == (val(G(low(x & ~3))) >> 1) | 1
    for _ in range(20000):
        x = rng.randrange(1 << rng.randrange(1, 60)); assert Fb(x) == F(x), x
    S, P = seq(), pipe()
    Q = [r for r in P if r[2][0] != 't']
    xs = list(range(400)) + [rng.randrange(1 << rng.randrange(1, 20)) for _ in range(200)]
    for x in xs:
        t = 0; y = x
        while y not in CYC: y = F(y); t += 1
        cnt = {}
        nf = rewrite(S, ['L'] + list(low(x)) + ['Rz', 'E'], count=cnt)
        assert sum(v for k, v in cnt.items() if k.startswith('t')) == t, (x, t, cnt)
        assert ''.join(c for c in nf if c in '01').rstrip('0') == low(y)
        # pipelined: fire one tick, settle
        w = ['L'] + list(low(x)) + ['E']
        for l, r, nm in ticks(('L',), ('L',)):
            if tuple(w[:len(l)]) == l: w[:len(l)] = r; break
        nf = rewrite(Q, w)
        assert ''.join(c for c in nf if c in '01').rstrip('0') == low(F(x)), (x, nf)
    print('ok; seq rules', len(S), 'pipe rules', len(P))

if __name__ == '__main__':
    a = sys.argv[1:]
    names = set(a[1].split(',')) if len(a) > 1 else None
    if a[0] == 'test': test()
    elif a[0] == 'pipe': sys.stdout.write(emit(pipe(), names))
    elif a[0] == 'seq': sys.stdout.write(emit(seq(), None, names or ()))
