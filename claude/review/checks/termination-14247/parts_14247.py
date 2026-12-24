"""14247 on the block alphabet a = 0, b = 10, c = 111 (low cell first).

Every value after the first tick is a word over a, b, c, with at most one
extra low 1.  On such words the substitution G is a three-state transducer
on blocks (S aligned, P owes the next block one cell, H holds a 1):

  S a -> a S     S b -> c P     S c -> b H
  P a -> S       P b -> a S     P c -> b S
  H a -> c P     H b -> b a S   H c -> b b S

and two or three ticks of the machine are

  c X -> b T(X)   b X -> a T(X)              one tick
  a a X -> T T(X)   a b X -> a T T(X)   a c X -> T(b T(X))    two ticks

Usage: parts_14247.py test | pipe [STRICT,..] | seq [DROP,..]
"""
import sys, random
sys.path.insert(0, __file__.rsplit('/claude/', 1)[0])
from srs_14247 import F, low, rewrite
from blocks_14247 import G, val

BITS = {'a': '0', 'b': '10', 'c': '111'}
HEAD = [('S', 'a', 'a', 'S'), ('S', 'b', 'c', 'P'), ('S', 'c', 'b', 'H'),
        ('P', 'a', '', 'S'), ('P', 'b', 'a', 'S'), ('P', 'c', 'b', 'S'),
        ('H', 'a', 'c', 'P'), ('H', 'b', 'ba', 'S'), ('H', 'c', 'bb', 'S')]
TICK = [('c', 'bS'), ('b', 'aS'), ('aa', 'SS'), ('ab', 'aSS'), ('ac', 'SbS')]
CYCW = ['', 'cb', 'bc', 'abc', 'acb']          # 0, 15, 29, 58, 30 as block words

def bits(w): return ''.join(BITS[x] for x in w)

def Tr(w):
    """The transducer on a block word followed by zeros."""
    out = ''; q = 'S'
    for x in w + 'aa':
        for s, i, o, s2 in HEAD:
            if s == q and i == x: out += o; q = s2; break
    assert q == 'S'
    return out.rstrip('a')

def blocks(x):
    """Block word of a number in the image of G, or None."""
    w = low(x); out = ''; i = 0
    while i < len(w):
        if w[i] == '0': out += 'a'; i += 1
        elif w[i:i + 3] == '111': out += 'c'; i += 3
        elif (w[i:i + 2] + '0')[:2] == '10': out += 'b'; i += 2
        else: return None
    return out

def body(done):
    R = [((s, i), tuple(o) + (s2,), f'{s}{i}') for s, i, o, s2 in HEAD]
    R += [(('S', 'E'), tuple(done) + ('E',), 'SE'), (('P', 'E'), ('S', 'E'), 'PE'),
          (('H', 'E'), ('c', 'S', 'E'), 'HE')]
    return R

def ticks(L, H):
    return [(L + tuple(l), H + tuple(r), 't' + l) for l, r in TICK] + \
           [(L + ('a', 'E'), H + ('E',), 'taE')]

def pipe():
    """Pipelined, with an eraser Z for high a's.  Never terminates."""
    Z = [(('a', 'Z'), ('Z',), 'za'), (('b', 'Z'), ('b',), 'zb'), (('c', 'Z'), ('c',), 'zc'),
         (('L', 'Z'), ('L',), 'zL'), (('S', 'Z'), ('S',), 'zS'), (('P', 'Z'), ('P',), 'zP'),
         (('H', 'Z'), ('H',), 'zH')]
    return body(['Z']) + Z + ticks(('L',), ('L',))

def seq():
    """Sequential.  The return letter reads the block word high block first
    and L starts the next step only off the cycles.  Terminates on a block
    word exactly when its orbit enters a cycle."""
    words = [w[::-1] for w in CYCW]
    nodes = {w[:i] for w in words for i in range(len(w) + 1)}
    name = lambda n: 'R' + (n or 'z')
    R = body([name('')])
    for n in sorted(nodes) + [None]:
        nm = 'RN' if n is None else name(n)
        for x in 'abc':
            if n is None: tgt = 'RN'
            else:
                m = n if (n == '' and x == 'a') else n + x
                tgt = name(m) if m in nodes else 'RN'
            R.append(((x, nm), (tgt, x), f'ret {nm} {x}'))
        if n is None or n not in words:
            R.append((('L', nm), ('L', 'T'), f'go {nm}'))
    # the first of two passes uses primed heads that vanish at the end marker
    pr = {'S': "S1", 'P': "P1", 'H': "H1"}
    R += [((pr[s], i), tuple(o) + (pr[s2],), f'{s}{i}1') for s, i, o, s2 in HEAD]
    R += [(('S1', 'E'), ('E',), 'SE1'), (('P1', 'E'), ('S1', 'E'), 'PE1'),
          (('H1', 'E'), ('c', 'S1', 'E'), 'HE1')]
    out = []
    for l, r, nm in ticks(('T',), ()):
        r = list(r)
        if r.count('S') == 2: r[len(r) - 1 - r[::-1].index('S')] = 'S1'
        if nm == 'taE': r = ['Rz', 'E']
        out.append((l, tuple(r), nm))
    return R + out

def emit(R, strict=None, drop=()):
    rs = []
    for l, r, nm in R:
        if nm in drop: continue
        rel = strict is not None and nm not in strict
        rs.append(f"{' '.join(l)} {'->=' if rel else '->'} {' '.join(r)}")
    return '(RULES\n  ' + ' ,\n  '.join(rs) + '\n)\n'

def macro(w):
    """One tick rule on a block word: (new block word, ticks used)."""
    for l, r in TICK:
        if w.startswith(l):
            X = w[len(l):]
            res = {'c': lambda: 'b' + Tr(X), 'b': lambda: 'a' + Tr(X), 'aa': lambda: Tr(Tr(X)),
                   'ab': lambda: 'a' + Tr(Tr(X)), 'ac': lambda: Tr('b' + Tr(X))}[l]()
            return res.rstrip('a'), len(l)
    if w in ('', 'a'): return '', 2
    raise ValueError(w)

def test():
    rng = random.Random(4)
    # the transducer is G
    for _ in range(20000):
        w = ''.join(rng.choice('abc') for _ in range(rng.randrange(0, 25)))
        assert val(bits(Tr(w))) == val(G(bits(w))), w
    # the tick rules are F or F^2
    n = 0
    for x in list(range(1 << 13)) + [rng.randrange(1 << rng.randrange(1, 50)) for _ in range(20000)]:
        y = F(x); w = blocks(y)
        if w is None: w = blocks(F(y))      # F(x) = 1 G(.) for even x
        assert w is not None, x
        w = w.rstrip('a'); n += 1
        v, k = macro(w)
        y = val(bits(w))
        for _ in range(k): y = F(y)
        assert val(bits(v)) == y, (x, w, v)
    # rewriting systems
    S, P = seq(), pipe()
    for _ in range(300):
        w = ''.join(rng.choice('abc') for _ in range(rng.randrange(0, 14))).rstrip('a')
        t = 0; u = w
        while u not in CYCW: u, k = macro(u); t += 1
        cnt = {}
        nf = rewrite(S, ['L'] + list(w) + ['Rz', 'E'], count=cnt)
        assert sum(v for k, v in cnt.items() if k[0] == 't') == t, (w, t, cnt)
        assert ''.join(c for c in nf if c in 'abc').rstrip('a') == u, (w, nf, u)
    print('ok;', n, 'numbers; seq rules', len(S), 'pipe rules', len(P))

if __name__ == '__main__':
    a = sys.argv[1:]
    names = set(a[1].split(',')) if len(a) > 1 else None
    if a[0] == 'test': test()
    elif a[0] == 'pipe': sys.stdout.write(emit(pipe(), names))
    elif a[0] == 'seq': sys.stdout.write(emit(seq(), None, names or ()))
