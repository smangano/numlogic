# embed.py - checks for paper/small-machine-undecidable.md
#
# 1. machine(m, alpha, beta) builds the scanning machine F_g of Lemma A for
#    g(r + m*h) = alpha[r]*h + beta[r], as a table in the convention of show.py
#    (start state 0, T[q,b] = (next state, emitted bit), wire 0 of the output dropped).
# 2. collatz_form(C, K) turns a counter machine into such a g (Lemma B).
# 3. wrapper(M, KM) builds the restarting counter machine R_M (Lemma C).
# Run: python3 -B claude-machines/embed.py
import sys
from itertools import product

# ---------------------------------------------------------------- Lemma A
def machine(m, alpha, beta):
    l = max(1, (m - 1).bit_length()); k = l + 1
    blk = lambda d: (1,) + tuple((d >> i) & 1 for i in range(l))
    Z = (0,) * k
    def close(valid, d, a, c, any_):          # at the end of a block with index >= 1
        if valid:
            t = a * d + c
            return ('run', 0, 0, 0, a, t // m, blk(t % m), True)
        return flush(c, not any_)
    def flush(c, first):                      # choose the block for the next position
        if first or c: return ('flush', 0, c // m, blk(c % m))
        return ('dead',)
    def delta(s, b):
        if s == ('start',): return (('copy',) if b == 0 else ('b0', 1, 0)), 0
        if s == ('copy',): return s, b
        if s == ('dead',): return s, 0
        if s[0] == 'b0':                      # reading the digit of block 0, emitting zeros
            _, p, acc = s; acc |= b << (p - 1)
            if p < k - 1: return ('b0', p + 1, acc), 0
            if acc >= m: return ('dead',), 0
            return ('run', 0, 0, 0, alpha[acc], beta[acc], Z, False), 0
        if s[0] == 'run':                     # reading block j >= 1, emitting the block held back
            _, p, mk, acc, a, c, pend, any_ = s
            if p == 0: mk = b
            else: acc |= b << (p - 1)
            if p < k - 1: return ('run', p + 1, mk, acc, a, c, pend, any_), pend[p]
            return close(mk == 1 and acc < m, acc, a, c, any_), pend[p]
        if s[0] == 'flush':                   # input ignored
            _, p, c, cur = s
            if p < k - 1: return ('flush', p + 1, c, cur), cur[p]
            return flush(c, False), cur[p]
    idx = {('start',): 0}; order = [('start',)]; T = {}
    for s in order:
        for b in (0, 1):
            t, o = delta(s, b)
            if t not in idx: idx[t] = len(order); order.append(t)
            T[idx[s], b] = (idx[t], o)
    return T, len(order), k

def quiet_states(T, n):                       # states from which zeros give only zeros
    q = set(range(n)); changed = True
    while changed:
        changed = False
        for s in list(q):
            if T[s, 0][1] or T[s, 0][0] not in q: q.discard(s); changed = True
    return q

def preserves_finite(T, n):                   # from every state, zeros give finitely many ones
    good = {}                                 # state -> its zero-path ends in a cycle emitting zeros
    for s in range(n):
        path = []; t = s
        while t not in good and t not in path: path.append(t); t = T[t, 0][0]
        if t in good: v = good[t]
        else: v = all(T[u, 0][1] == 0 for u in path[path.index(t):])
        for u in path: good[u] = v
    return all(good.values())

def step(T, quiet, x):
    q = i = y = 0
    while (x >> i) or q not in quiet:
        q2, o = T[q, (x >> i) & 1]
        if o and i > 0: y |= 1 << (i - 1)
        q = q2; i += 1
    return y

def enc(N, B, m):
    l = max(1, (m - 1).bit_length()); k = l + 1; x = 0
    for j in range(B):
        x |= (1 | ((N % m) << 1)) << (j * k); N //= m
    assert N == 0
    return x

def dec(x, m):                                # (N, B) if x is a clean encoding, else None
    l = max(1, (m - 1).bit_length()); k = l + 1; N = B = 0
    while x:
        blkv = x & ((1 << k) - 1); x >>= k
        if not blkv & 1 or (blkv >> 1) >= m: return None
        N += (blkv >> 1) * m ** B; B += 1
    return (N, B) if B else None

def ndig(N, m):
    d = 0
    while N: N //= m; d += 1
    return d

def check_machine(name, m, alpha, beta, Nmax, garbage_bits):
    g = lambda N: alpha[N % m] * (N // m) + beta[N % m]
    T, n, k = machine(m, alpha, beta); quiet = quiet_states(T, n)
    assert preserves_finite(T, n)
    for N in range(Nmax):                     # 2k ticks = one step of g
        for B in range(max(1, ndig(N, m)), ndig(N, m) + 4):
            x = enc(N, B, m)
            for _ in range(2 * k): x = step(T, quiet, x)
            Y = g(N); assert dec(x, m) == (Y, max(B - 1, ndig(Y, m), 1)), (N, B)
    worst = 0
    for x in range(1, 1 << garbage_bits):     # every input becomes clean or zero
        y = x; t = 0
        while y and dec(y, m) is None: y = step(T, quiet, y); t += 1
        assert t <= x.bit_length() + 2 * k; worst = max(worst, t)
    print(f"{name}: modulus {m}, block {k} wires, {n} states; g matched for N<{Nmax}; "
          f"all inputs below 2^{garbage_bits} clean within {worst} ticks")
    return T, n, k, quiet

# ---------------------------------------------------------------- Lemma B
PR = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
def collatz_form(C, K):
    """C: list of ('inc',i,q1) | ('dec',i,q1,q2) | ('halt',), counters 0..K-1."""
    Q = len(C); P = 1
    for p in PR[:K]: P *= p
    m = Q * P; alpha = []; beta = []
    for r in range(m):
        q, nu = r % Q, r // Q; ins = C[q]
        if ins[0] == 'halt': a, b = m, r
        elif ins[0] == 'inc': p = PR[ins[1]]; a, b = p * m, ins[2] + Q * p * nu
        else:
            p = PR[ins[1]]
            if nu % p == 0: a, b = m // p, ins[2] + Q * (nu // p)
            else: a, b = m, ins[3] + Q * nu
        alpha.append(a); beta.append(b)
    return m, alpha, beta

def cstep(C, q, c):
    ins = C[q]; c = list(c)
    if ins[0] == 'halt': return q, tuple(c)
    if ins[0] == 'inc': c[ins[1]] += 1; return ins[2], tuple(c)
    if c[ins[1]] > 0: c[ins[1]] -= 1; return ins[2], tuple(c)
    return ins[3], tuple(c)

def code(C, K, q, c, u=1):
    n = u
    for i in range(K): n *= PR[i] ** c[i]
    return q + len(C) * n

def check_form(name, C, K, cmax, steps):
    m, alpha, beta = collatz_form(C, K)
    g = lambda N: alpha[N % m] * (N // m) + beta[N % m]
    cnt = 0
    for q in range(len(C)):
        for c in product(range(cmax), repeat=K):
            for u in (1, PR[K], PR[K] * PR[K + 1]):
                qq, cc, N = q, c, code(C, K, q, c, u)
                for _ in range(steps):
                    qq, cc = cstep(C, qq, cc); N = g(N); assert N == code(C, K, qq, cc, u)
                cnt += 1
    print(f"{name}: modulus {m}; g follows the counter machine from {cnt} configurations for {steps} steps")
    return m, alpha, beta

# ---------------------------------------------------------------- Lemma C
def wrapper(M, KM):
    """M: counter machine on counters 0..KM-1, start state 0, input in counter 0.
    R uses counters W, T, X_0..X_{KM-1}, S, Z.  State 0 of R is the start of a round."""
    W, Tc = 0, 1; X = lambda i: 2 + i; S = 2 + KM; Zc = 3 + KM; K = 4 + KM
    R = []; new = lambda: (R.append(None), len(R) - 1)[1]
    def clear(i, entry, nxt): R[entry] = ('dec', i, entry, nxt)
    def copy(src, dst, entry, nxt):           # dst += src using Z (Z = 0 on a clean entry)
        a, b, back, c = new(), new(), new(), new()
        R[entry] = ('dec', src, a, back); R[a] = ('inc', dst, b); R[b] = ('inc', Zc, entry)
        R[back] = ('dec', Zc, c, nxt); R[c] = ('inc', src, back)
    start = new(); halt = new(); R[halt] = ('halt',)
    cl = [start] + [new() for _ in range(KM + 1)]; cp1 = new(); cp2 = new()
    sim = [new() for _ in M]; tick = [new() for _ in M]; bump = new()
    for j, i in enumerate([X(i) for i in range(KM)] + [S, Zc]):
        clear(i, cl[j], cl[j + 1] if j + 1 < len(cl) else cp1)
    copy(W, X(0), cp1, cp2); copy(Tc, S, cp2, sim[0])
    for q, ins in enumerate(M):
        if ins[0] == 'halt': R[sim[q]] = ('dec', S, halt, halt); R[tick[q]] = ('dec', S, halt, halt); continue
        R[sim[q]] = ('dec', S, tick[q], bump)                 # clock out: end the round
        if ins[0] == 'inc': R[tick[q]] = ('inc', X(ins[1]), sim[ins[2]])
        else: R[tick[q]] = ('dec', X(ins[1]), sim[ins[2]], sim[ins[3]])
    R[bump] = ('inc', Tc, start)
    return R, K, halt

def check_wrapper(name, M, KM, cmax, total):
    R, K, halt = wrapper(M, KM); worst = 0
    if total:                                 # R halts from every configuration
        for q in range(len(R)):
            for c in product(range(cmax), repeat=K):
                qq, cc, t = q, c, 0
                while qq != halt:
                    qq, cc = cstep(R, qq, cc); t += 1; assert t < 10 ** 6
                worst = max(worst, t)
        print(f"{name}: R has {len(R)} states, {K} counters; halts from all "
              f"{len(R) * cmax ** K} configurations with counters below {cmax} (longest {worst} steps)")
    else:                                     # T grows without bound from a clean start
        for w in range(cmax):
            qq, cc = 0, (w,) + (0,) * (K - 1); seen = 0
            for _ in range(200000):
                qq, cc = cstep(R, qq, cc); seen = max(seen, cc[1])
                if qq == halt: break
            print(f"{name}: from W={w}, T=0: " + ("halts" if qq == halt else f"no halt, T reached {seen}"))
    return R, K

if __name__ == "__main__":
    # Lemma A on shortcut Collatz, 5x+1, and a three-branch map
    T, n, k, quiet = check_machine("shortcut Collatz", 2, [1, 3], [0, 2], 3000, 16)
    for x in range(1, 1 << 14):               # and every input cycles, as Collatz does in this range
        y = x; seen = set()
        while y and dec(y, 2) is None: y = step(T, quiet, y)
        while y and y not in seen:
            seen.add(y)
            for _ in range(2 * k): y = step(T, quiet, y)
        assert y == 0 or dec(y, 2)[0] in (0, 1, 2), x
    print("shortcut Collatz machine: every input below 2^14 ends at 0 or in the value cycles 0 and 1,2")
    check_machine("(5x+1)/2", 2, [1, 5], [0, 3], 2000, 14)
    check_machine("mod-3 map", 3, [2, 4, 1], [1, 2, 0], 2000, 14)
    # Lemma B on a two-counter machine: move counter 0 to counter 1 doubled, then halt
    C = [('dec', 0, 1, 3), ('inc', 1, 2), ('inc', 1, 0), ('halt',)]
    m, a, b = check_form("mover", C, 2, 5, 30)
    check_machine("mover as a scanning machine", m, a, b, 3000, 13)
    # Lemma C: a total machine and a machine that halts only on input 0
    Mtot = [('dec', 0, 0, 1), ('halt',)]
    Mpart = [('dec', 0, 1, 2), ('inc', 0, 0), ('halt',)]
    check_wrapper("total M", Mtot, 1, 3, True)
    check_wrapper("partial M", Mpart, 1, 3, False)
    R, K, _ = wrapper(Mtot, 1)
    check_form("R for total M", R, K, 2, 40)
