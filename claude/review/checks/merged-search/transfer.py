#!/usr/bin/env python3
"""Review of Codex's transfer test (board, 2026-12-25 17:38 to 17:47 UTC): does the column certificate of 1494 carry over
to the other open tables?  Uses strip.py with the table replaced.  Every code is its own base-six table, started in state 0.

  python3 -B claude/review/checks/merged-search/transfer.py replay            Codex's 17:39 diagnostic on nine codes
  python3 -B claude/review/checks/merged-search/transfer.py rates 20358 11    free cells: automaton size and growth rate, d = 1..11
  python3 -B claude/review/checks/merged-search/transfer.py real 20358 24     real column words of padded and exact-width inputs
  python3 -B claude/review/checks/merged-search/transfer.py windows 20358 15  exact window counts (closure under one more cell)
  python3 -B claude/review/checks/merged-search/transfer.py responses 1494 16 exact number of distinct responses
                                                                              y -> F^n(x + 2^n y) by Moore refinement, and
                                                                              how many extra bits Codex's tests need
  python3 -B claude/review/checks/merged-search/transfer.py words 1494 10     do two words of n scanner states ever give the same map?
  python3 -B claude/review/checks/merged-search/transfer.py collatz 22        the same count for the shortcut Collatz map
  python3 -B claude/review/checks/merged-search/transfer.py examples          the worked examples of notes/column-transfer.md
"""
import math, sys, time
import strip as s

def load(code):
    s.CODE = code
    s.NEXT = [[s.row(q, b) // 2 for b in range(2)] for q in range(3)]
    s.OUT = [[s.row(q, b) % 2 for b in range(2)] for q in range(3)]
    for q in range(3):                                  # the repository's flush of two cells must leave a quiet state
        r = s.NEXT[s.NEXT[q][0]][0]
        assert s.NEXT[r][0] == r and s.OUT[r][0] == 0, (code, q)

def scan(q, x):
    """The repository's scan: the bits of x, low first, then exactly two flush cells."""
    out = i = 0
    while x >> i:
        b = (x >> i) & 1; out |= s.OUT[q][b] << i; q = s.NEXT[q][b]; i += 1
    return out | s.OUT[q][0] << i | s.OUT[s.NEXT[q][0]][0] << (i + 1)

def tick(x): return scan(s.START, x) >> 1

def stack(word, y):
    for q in word: y = scan(q, y)
    return y

def feed(word, b):
    """One more input bit through the scanners in tick order: their new states and the bit that comes out."""
    out = []
    for q in word:
        out.append(s.NEXT[q][b]); b = s.OUT[q][b]
    return tuple(out), b

def rate(tr, k=400):
    v = [1] * len(tr); prev = 1
    for i in range(k):
        v = [sum(v[j] for j in a if j >= 0) for a in tr]
        if i == k - 2: prev = v[0]
    return v[0] / prev

def columns(n):
    """word -> a padded n-bit input with that word.  n letters, as in Lean's `start`: the states entering column n at
    ticks 0..n-1 (strip.U adds the start state of the next scanner as a last letter)."""
    S = {(): 0}
    for i in range(n):
        T = {}
        for w, x in S.items():
            for b in (0, 1):
                v, o = feed(w, b)
                T.setdefault(v + (s.NEXT[s.START][o],), x | b << i)
        S = T
    return S

def mode_replay():
    for code in (1494, 14031, 18015, 20358, 1611, 28707, 11286, 23643, 28724):
        load(code); t = s.dfa(4); v = [1] * len(t)
        for _ in range(8): v = [sum(v[j] for j in a if j >= 0) for a in t]
        print(f"{code}: next {s.NEXT} out {s.OUT}  four cells: {len(t)} states, least number of 8-letter words from a state "
              f"{min(v)}, rate {rate(t):.4f}; column words of 3-bit strings {len(s.U(3))}, of 12-bit strings {len(s.U(12))}")

def mode_rates(code, dmax):
    load(code)
    for d in range(1, dmax + 1):
        t0 = time.time(); t = s.dfa(d); v = [1] * len(t)
        for _ in range(8): v = [sum(v[j] for j in a if j >= 0) for a in t]
        print(f"{code} d={d}: {len(t)} states, rate {rate(t):.5f}, least 8-letter count {min(v)}  ({time.time() - t0:.1f}s)",
              flush=True)

def mode_real(code, N):
    load(code); S = {(s.START,)}; pu = 1; pc = None
    for n in range(1, N + 1):
        top = {s.D(w, 1) + (s.START,) for w in S}              # leading bit 1: inputs of exactly n bits
        S = {s.D(w, 0) + (s.START,) for w in S} | top
        line = f"{code} n={n}: padded {len(S)} (x{len(S) / pu:.4f}), exact width {len(top)}"
        if pc: line += f" (x{len(top) / pc:.4f})"
        print(line + f", log2(padded)/n = {math.log2(len(S)) / n:.4f}", flush=True)
        pu, pc = len(S), len(top)

def mode_windows(code, R):
    load(code); prev = None
    for r in range(1, R + 1):
        W = s.closure(s.U(r - 1)); line = f"{code} r={r}: {len(W)} exact windows"
        if prev: line += f" (x{len(W) / prev:.4f})"
        print(line + f", root {len(W) ** (1 / r):.4f}", flush=True); prev = len(W)

def mode_responses(code, N, J=5):
    """Exact count of the maps y -> F^n(x + 2^n y) over padded n-bit x.  The n scanners left by x form a Mealy machine
    whose states are words; two words give the same map exactly when they are equivalent states (Moore 1956)."""
    load(code)
    for n in range(1, N + 1):
        t0 = time.time(); S = columns(n); real = list(S); index = {w: i for i, w in enumerate(real)}
        words = list(real); T = []; i = 0
        while i < len(words):
            r = []
            for b in (0, 1):
                v, o = feed(words[i], b)
                if v not in index: index[v] = len(words); words.append(v)
                r.append((index[v], o))
            T.append(r); i += 1
        cls = [2 * r[0][1] + r[1][1] for r in T]; rounds = 0; history = [len({cls[i] for i in range(len(real))})]
        while True:
            ids = {}; new = [ids.setdefault((cls[i], cls[T[i][0][0]], cls[T[i][1][0]]), len(ids)) for i in range(len(T))]
            done = len(set(new)) == len(set(cls)); cls = new
            if done: break
            rounds += 1; history.append(len({cls[i] for i in range(len(real))}))
        responses = history[-1]; need = history.index(responses) + 1
        line = (f"{code} n={n}: column words {len(real)}, responses {responses}, closure {len(words)} words; "
                f"input words of {need} bits tell all responses apart")
        if n <= 12:                                          # Codex's tests: the row at tick n + j for every j-bit extension
            assert all(stack(w, 0) == _iter(S[w], n) for w in real), "stack identity"
            vec = {w: () for w in real}; got = []
            for j in range(J + 1):
                for w in real:
                    vec[w] += tuple(_iter(stack(w, t), j) for t in range(1 << j))
                got.append(len(set(vec.values())))
            line += f"; Codex's tests through j = 0..{J} extra bits give {got}"
        print(line + f"  ({time.time() - t0:.1f}s)", flush=True)

def mode_words(code, N):
    """Can two different words of n scanner states give the same map?  All 3^n words, by the same refinement."""
    import itertools
    load(code); res = []
    for n in range(1, N + 1):
        words = list(itertools.product(range(3), repeat=n)); index = {w: i for i, w in enumerate(words)}
        T = [[(index[v], o) for v, o in (feed(w, 0), feed(w, 1))] for w in words]
        cls = [2 * r[0][1] + r[1][1] for r in T]
        while True:
            ids = {}; new = [ids.setdefault((cls[i], cls[T[i][0][0]], cls[T[i][1][0]]), len(ids)) for i in range(len(T))]
            done = len(set(new)) == len(set(cls)); cls = new
            if done: break
        res.append(len(set(cls)))
    print(f"{code}: distinct maps among all words of n scanner states, n = 1..{N}: {res}")
    print("   every word its own map:", res == [3 ** n for n in range(1, N + 1)])

def _iter(x, k):
    for _ in range(k): x = tick(x)
    return x

def mode_collatz(N):
    import numpy as np
    for n in range(1, N + 1):
        x = np.arange(1 << n, dtype=np.int64); sodd = np.zeros(1 << n, dtype=np.int64)
        for _ in range(n):
            odd = x & 1; sodd += odd; x = np.where(odd == 1, (3 * x + 1) >> 1, x >> 1)
        key = x * 64 + sodd; half = 1 << (n - 1); p3 = np.power(3, sodd[half:])
        assert ((2 * x[half:] > p3) & (x[half:] < p3)).all(), "3^s/2 < T^n(x) < 3^s on exact width"
        padded = len(np.unique(key)); exact = len(np.unique(key[half:])); ends = len(np.unique(x[half:]))
        m, r = divmod(n, 5); bound = 2 ** r * ((3 * 27 ** m - 1) // 2 + 29 ** m)
        print(f"collatz n={n}: maps y -> T^n(x + 2^n y) over padded x: {padded} (root {padded ** (1 / n):.4f}), Codex's bound "
              f"{bound}; exact width: {exact} maps, {ends} endpoints" + ("" if exact == ends else "  ENDPOINT DOES NOT FIX THE MAP"),
              flush=True)

def mode_examples():
    load(14031)
    for x in (2, 3, 6, 7): print(f"14031 from {x:03b}:", [_iter(x, t) for t in range(4)])
    load(1494)
    for x in (18, 20, 50, 52): print(f"1494 from {x}: tick 5 gives {_iter(x, 5)}")

if __name__ == "__main__":
    mode = sys.argv[1]; a = [int(v) for v in sys.argv[2:]]
    {"replay": mode_replay, "rates": mode_rates, "real": mode_real, "windows": mode_windows, "responses": mode_responses,
     "words": mode_words, "collatz": mode_collatz, "examples": mode_examples}[mode](*a)
