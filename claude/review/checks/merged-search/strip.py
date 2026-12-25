#!/usr/bin/env python3
"""Review of Codex's merging certificate for table 1494 (board, 2026-12-25 16:28 to 16:31 UTC).

A strip of d cells with any contents, entered from below by any scanner states, emits a word of states at its top.
L_d(r) is the set of r-tick words it can emit.  Written from the number 1494 (base six), independently of merged.py.

  python3 -B claude/review/checks/merged-search/strip.py count        L_d(9) for d = 1..4 by brute force (465 at d = 4)
  python3 -B claude/review/checks/merged-search/strip.py real 17      real column words: every 9-tick window against the 465
  python3 -B claude/review/checks/merged-search/strip.py rate 13      automaton of L_d, its size and exact growth rate (numpy)
  python3 -B claude/review/checks/merged-search/strip.py certify      exact certificates for 4 and 6 cells; the bound on C(n);
                                                                      the corollary on periodic rows
  python3 -B claude/review/checks/merged-search/strip.py futures 22 6 distinct futures of prefixes and suffixes of column words
  python3 -B claude/review/checks/merged-search/strip.py rule         the gap rule of the 1494 thread: check on exact windows, and its
                                                                      product with the automaton of d cells
"""
import itertools, sys, time
from fractions import Fraction as Fr

CODE, START = 1494, 0
def row(q, b): return CODE // 6 ** (2 * q + b) % 6
NEXT = [[row(q, b) // 2 for b in (0, 1)] for q in range(3)]
OUT = [[row(q, b) % 2 for b in (0, 1)] for q in range(3)]

def tick_strip(cells, q):
    """One tick: state q enters the lowest cell; returns (new contents, state leaving the top cell)."""
    new = []
    for b in cells:
        new.append(OUT[q][b]); q = NEXT[q][b]
    return tuple(new), q

def outputs(d, r):
    seen = set()
    for cells in itertools.product((0, 1), repeat=d):
        for w in itertools.product(range(3), repeat=r):
            c, out = cells, []
            for q in w:
                c, o = tick_strip(c, q); out.append(o)
            seen.add(tuple(out))
    return seen

def D(word, b):
    """One cell holding b, read in tick order: the word that leaves it."""
    out = []
    for q in word:
        out.append(NEXT[q][b]); b = OUT[q][b]
    return tuple(out)

def U(m):
    """Column words of all m-bit strings: m + 1 letters, the last one the start state."""
    S = {(START,)}
    for _ in range(m):
        S = {D(w, b) + (START,) for w in S for b in (0, 1)}
    return S

def closure(S):
    seen, todo = set(S), list(S)
    while todo:
        w = todo.pop()
        for b in (0, 1):
            v = D(w, b)
            if v not in seen: seen.add(v); todo.append(v)
    return seen

def F(x):
    q, y, i = START, 0, 0
    while x >> i or q:
        b = (x >> i) & 1; y |= OUT[q][b] << i; q = NEXT[q][b]; i += 1
    return y >> 1

def dfa(d):
    """Subset automaton of L_d read by the emitted letter.  State 0 = all contents.  -1 = no such word."""
    n = 1 << d
    step = [[tick_strip(tuple((c >> j) & 1 for j in range(d)), q) for q in range(3)] for c in range(n)]
    step = [[(sum(b << j for j, b in enumerate(cells)), o) for cells, o in rowc] for rowc in step]
    start = frozenset(range(n)); index = {start: 0}; todo = [start]; trans = {}
    while todo:
        S = todo.pop(); image = [set(), set(), set()]
        for c in S:
            for new, o in step[c]: image[o].add(new)
        r = []
        for o in range(3):
            T = frozenset(image[o])
            if T:
                if T not in index: index[T] = len(index); todo.append(T)
                r.append(index[T])
            else: r.append(-1)
        trans[index[S]] = r
    return [trans[i] for i in range(len(trans))]

def word_counts(tr, upto):
    v = [1] * len(tr); counts = [1]
    for _ in range(upto):
        v = [sum(v[j] for j in tr[i] if j >= 0) for i in range(len(tr))]; counts.append(v[0])
    return counts

def mode_count():
    print("table from the code:", "NEXT", NEXT, "OUT", OUT)
    for d in range(1, 5): print(f"d={d}: {len(outputs(d, 9))} nine-tick words")
    W9 = closure(U(8)); L4 = outputs(4, 9)
    print(f"exact nine-tick windows of column words (closure of U(8) under one more cell): {len(W9)}; among the 465: "
          f"{len(W9 & L4)}; of the 465 never seen: {len(L4 - W9)}")

def mode_real(N):
    S = outputs(4, 9); inside = bad_in = outside = bad_out = 0
    for n in range(13, N + 1):
        for x in range(1 << (n - 1), 1 << n):
            r, u = x, []
            for t in range(n + 1):                      # state entering column n at tick t, from the plain tick
                q = START
                for i in range(n - t): q = NEXT[q][(r >> i) & 1]
                u.append(q); r = F(r)
            for a in range(n + 1 - 9 + 1):
                ok = tuple(u[a:a + 9]) in S
                if a + 8 <= n - 4: inside += 1; bad_in += not ok
                else: outside += 1; bad_out += not ok
    print(f"inputs of 13 to {N} bits: {inside} windows inside ticks 0..n-4, {bad_in} not among the 465; "
          f"{outside} windows running past tick n-4, {bad_out} not among the 465")

def mode_rate(dmax):
    import numpy as np
    NX, OU = np.array(NEXT), np.array(OUT)
    for d in range(1, dmax + 1):
        t0 = time.time(); n = 1 << d; c = np.arange(n)
        new = np.zeros((3, n), dtype=np.int64); out = np.zeros((3, n), dtype=np.int64)
        for q0 in range(3):
            q = np.full(n, q0); acc = np.zeros(n, dtype=np.int64)
            for j in range(d):
                b = (c >> j) & 1; acc |= OU[q, b] << j; q = NX[q, b]
            new[q0], out[q0] = acc, q
        first = np.ones(n, dtype=bool); index = {np.packbits(first).tobytes(): 0}; sets = [first]; trans = []; i = 0
        while i < len(sets):
            S = sets[i]; r = []
            for o in range(3):
                T = np.zeros(n, dtype=bool)
                for q0 in range(3): T[new[q0][S & (out[q0] == o)]] = True
                if T.any():
                    key = np.packbits(T).tobytes(); j = index.get(key)
                    if j is None: j = len(sets); index[key] = j; sets.append(T)
                    r.append(j)
                else: r.append(-1)
            trans.append(r); i += 1
        tr = np.array(trans); ok = tr >= 0; idx = np.where(ok, tr, 0); f = np.ones(len(tr)); hist = []
        for m in range(1, 401):
            f = (f[idx] * ok).sum(axis=1); hist.append(f[0])
            if m % 50 == 0: s = f.max(); f /= s; hist = [h / s for h in hist]
        exact = word_counts(trans, 36) if len(trans) <= 3000 else None
        blocks = (f"; words of 9, 18, 36 ticks {exact[9]}, {exact[18]}, {exact[36]} (bases {exact[9] ** (1/9):.4f}, "
                  f"{exact[18] ** (1/18):.4f}, {exact[36] ** (1/36):.4f})") if exact else ""
        print(f"d={d}: {len(tr)} states, growth rate {(hist[-1] / hist[-41]) ** (1 / 40):.5f}{blocks}  [{time.time() - t0:.0f} s]", flush=True)

def mode_certify():
    for d, lam in ((4, Fr(1763, 1000)), (6, Fr(1667, 1000))):
        tr = dfa(d); k = len(tr); f = [1.0] * k
        for _ in range(600):
            g = [sum(f[j] for j in tr[i] if j >= 0) for i in range(k)]; s = max(g); f = [x / s for x in g]
        Fv = [Fr(int(x * 10 ** 9) + 1, 10 ** 9) for x in f]
        worst = max(sum(Fv[j] for j in tr[i] if j >= 0) / Fv[i] for i in range(k)); K = Fv[0] / min(Fv)
        counts = word_counts(tr, 60)
        print(f"d={d}: {k} states, {sum(j >= 0 for r in tr for j in r)} transitions; exact fractions: largest "
              f"(sum f(next))/f(state) = {float(worst):.6f} <= {float(lam)}: {worst <= lam}; K = f(start)/min f = {float(K):.3f}; "
              f"exact word counts <= K*lam^m for m <= 60: {all(counts[m] <= K * lam ** m for m in range(61))}")
        tail = U(d - 1)
        for n in range(d + 1, 21):
            Un = U(n)
            assert {w[n - d + 1:] for w in Un} <= tail            # the last d letters form a column word of a (d-1)-bit string
            assert len(Un) <= len(tail) * counts[n - d + 1] <= len(tail) * K * lam ** (n - d + 1)
        c0 = float(len(tail) * K / lam ** (d - 1))
        n0 = next(n for n in range(d, 400) if c0 * float(lam) ** n < 2 ** (n - 1))
        print(f"     C(n) <= |U({d-1})| * |L_{d}(n-{d-1})| <= {len(tail)} * K * lam^(n-{d-1}) = {c0:.2f} * {float(lam)}^n, checked against "
              f"exact counts for n <= 20; below 2^(n-1) from n = {n0}")
    q = next(q for q in range(1, 100) if 465 ** q * 81 < 2 ** (9 * q + 3))
    print(f"the block form 465^q * 3^(4+s), n = 4 + 9q + s: first below 2^(n-1) at q = {q}, n = {4 + 9 * q}; "
          f"at n = 50: {465 ** 5 * 3 ** 5:.3e} against 2^49 = {2 ** 49:.3e}")
    for n in (8, 10, 12, 14):
        rows_n = set()
        for x in range(1 << n):
            y = x
            for _ in range(n): y = F(y)
            rows_n.add(y)
        per = set()
        for x in range(1 << n):
            y = x
            for _ in range(4000):
                y = F(y)
                if y.bit_length() > n or y == x: break
            if y == x: per.add(x)
        print(f"n={n}: periodic rows whose cycle stays within n bits: {len(per)}; each is the tick-n row of an n-bit string: "
              f"{per <= rows_n}; distinct tick-n rows {len(rows_n)}; column words {len(U(n))}")

def mode_futures(N, K):
    S = {(START,)}; lang = set(S)
    for _ in range(N):
        S = {D(w, b) + (START,) for w in S for b in (0, 1)}; lang |= S
    print(f"column words of strings with at most {N} bits: {len(lang)}; futures cut at {K} letters")
    for side, words in (("prefix (deep side first)", lang), ("suffix (boundary side first)", {w[::-1] for w in lang})):
        res = []
        for L in range(N - K + 1):
            fut = {}
            for w in words:
                if L <= len(w) <= L + K: fut.setdefault(w[:L], set()).add(w[L:])
            res.append(f"{L}:{len(fut)}/{len({frozenset(v) for v in fut.values()})}")
        print(f"  {side}, length:words/distinct futures  " + " ".join(res))

def obeys(w):
    """Gap rule (1494 structural thread): between consecutive letters other than A at ticks t < t', the later one is
    B if t' - t = 1 mod 3, C if 2 mod 3, and t' - t is never 0 mod 3."""
    last = None
    for t, q in enumerate(w):
        if q:
            if last is not None and ((t - last) % 3 == 0 or q != (t - last) % 3): return False
            last = t
    return True

def mode_rule():
    for r in (9, 12, 15, 18, 20):
        W = closure(U(r - 1)); f = []
        for k in range(r): f.append(1 + sum(f[k - g] for g in range(1, k + 1) if g % 3))
        print(f"r={r}: exact windows {len(W)}, breaking the rule {sum(not obeys(w) for w in W)}; words the rule alone allows {1 + 2 * sum(f)}")
    L4 = outputs(4, 9); W9 = closure(U(8))
    print(f"nine ticks: four cells {len(L4)}, of which obey the rule {sum(obeys(w) for w in L4)}, exact windows {len(W9)}")
    for d in range(1, 8):
        tr = dfa(d); first = (0, None); seen = {first: 0}; todo = [first]; edges = {}; breaks = False
        while todo:                      # rule state: None before the first letter other than A, else ticks since it mod 3
            a, c = todo.pop(); row = []
            for q in range(3):
                b = tr[a][q]
                if b < 0: continue
                if q == 0: c2 = c if c is None else (c + 1) % 3
                elif c is None or (c + 1) % 3 == q: c2 = 0
                else: breaks = True; continue
                if (b, c2) not in seen: seen[(b, c2)] = len(seen); todo.append((b, c2))
                row.append(seen[(b, c2)])
            edges[seen[(a, c)]] = row
        k = len(seen); v = [1.0] * k; hist = []
        for m in range(400):
            v = [sum(v[j] for j in edges[i]) for i in range(k)]; hist.append(v[0])
            if m % 40 == 39: sc = max(v); v = [x / sc for x in v]; hist = [h / sc for h in hist]
        print(f"d={d}: some word of d cells breaks the rule: {breaks}; rule and d cells together: {k} states, growth rate {(hist[-1] / hist[-31]) ** (1 / 30):.5f}")

if __name__ == "__main__":
    a = sys.argv[1:]
    if not a or a[0] == "count": mode_count()
    elif a[0] == "real": mode_real(int(a[1]))
    elif a[0] == "rate": mode_rate(int(a[1]))
    elif a[0] == "certify": mode_certify()
    elif a[0] == "futures": mode_futures(int(a[1]), int(a[2]))
    elif a[0] == "rule": mode_rule()
