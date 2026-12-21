"""Codex's zero-mask descent for 17262 (board 2026-12-21 07:22 and 07:25 UTC).

D(x) = 2^width(x) - 1 - x is the zero mask of the shortest word. E is the set of
positive x whose even positions (low bit = position 0) are all 1.
Claims tested:
  (a) x in E  <=>  F(F(x)) = x and x > 0          [exhaustive below 2^22; E up to width 36]
  (b) x not in E  =>  D(F(x)) < D(x)              [exhaustive below 2^22, and for ALL widths
                                                   by a finite product automaton]
  (c) V (sum of i+1 over zero positions) never rises [exhaustive below 2^22]
The automaton reads x low bit first, compares the two masks position by position with the
output one bit late, and keeps two verdicts: one counting the output zeros since its last 1
as part of the word, one not. The comparison is read after the flush at every reachable
state whose last input bit was 1.

Run: python3 -B claude/review/checks/mask_17262.py
"""
import os, sys, random
from itertools import product

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "..", "machines"))
from show import dec, step

CODE = 17262
T = dec(CODE, 3)
EQ, LT, GT = 0, 1, 2   # mask(F x) compared with mask(x)


def D(x): return (1 << x.bit_length()) - 1 - x
def V(x): return sum(i + 1 for i in range(x.bit_length()) if not (x >> i) & 1)
def inE(x): return x > 0 and all((x >> i) & 1 for i in range(0, x.bit_length(), 2))
def upd(c, my, mx): return c if my == mx else (GT if my else LT)


def quiet_set():
    out = set()
    for q in range(3):
        t = q; ok = True
        for _ in range(6):
            ok &= T[t, 0][1] == 0; t = T[t, 0][0]
        if ok: out.add(q)
    return out


def automaton():
    """Return the list of reachable terminal failures (empty means claim (b) holds at every width)."""
    QUIET = quiet_set()
    # state: scanner s, started (first emission pending discard), previous input bit,
    #        A, B verdicts, parity of the next input position, E flag so far, last input bit
    start = (0, 0, 0, EQ, EQ, 0, 1, 0)
    seen = {start}; todo = [start]; fails = []; terminals = 0
    while todo:
        n = todo.pop()
        s, st, prev, A, B, par, e, last = n
        if last:
            terminals += 1
            s2, A2, B2, mx = s, A, B, 1 - prev      # the pending output bit sits at the top input position
            first = True
            while True:
                if s2 in QUIET and not first: break
                if s2 in QUIET and first:
                    # show.step stops as soon as the input is exhausted and the state is quiet
                    break
                s2, o = T[s2, 0][0], T[s2, 0][1]
                m = mx if first else 0
                if o: A2 = upd(A2, 0, m); B2 = A2
                else: A2 = upd(A2, 1, m); B2 = upd(B2, 0, m)
                first = False
            if first:
                # no flush bit: the top input position has no output bit, so the output mask is 0 there
                B2 = upd(B2, 0, mx)
            if not e and B2 != LT: fails.append(n)
        for d in (0, 1):
            ns, o = T[s, d]
            ne = e and (d == 1 or par == 1)
            if not st:
                m = (ns, 1, d, A, B, 1 - par, ne, d)
            else:
                mx = 1 - prev
                if o: A2 = upd(A, 0, mx); B2 = A2
                else: A2 = upd(A, 1, mx); B2 = upd(B, 0, mx)
                m = (ns, 1, d, A2, B2, 1 - par, ne, d)
            if m not in seen: seen.add(m); todo.append(m)
    return len(seen), terminals, fails


def verdict_by_walk(x):
    """The automaton's verdict on one concrete x, for the differential test."""
    QUIET = quiet_set()
    s, st, prev, A, B = 0, 0, 0, EQ, EQ
    for i in range(x.bit_length()):
        d = (x >> i) & 1; ns, o = T[s, d]
        if st:
            mx = 1 - prev
            if o: A = upd(A, 0, mx); B = A
            else: A = upd(A, 1, mx); B = upd(B, 0, mx)
        s, st, prev = ns, 1, d
    mx = 1 - prev; first = True
    while s not in QUIET:
        s, o = T[s, 0][0], T[s, 0][1]
        m = mx if first else 0
        if o: A = upd(A, 0, m); B = A
        else: A = upd(A, 1, m); B = upd(B, 0, m)
        first = False
    if first: B = upd(B, 0, mx)
    return B


def main():
    N = 22
    a = b = c = 0
    for x in range(1, 1 << N):
        y = step(T, 3, x)
        cyc = step(T, 3, y) == x
        a += cyc != inE(x)
        b += (not inE(x)) and not D(y) < D(x)
        c += V(y) > V(x)
    print("below 2^%d: (a) mismatches %d, (b) failures %d, (c) rises of V %d" % (N, a, b, c))
    bad = 0; cnt = 0
    for w in range(1, 37):
        odd = [i for i in range(1, w, 2) if i != w - 1]
        for _ in range(min(1 << len(odd), 400)):
            x = sum(1 << i for i in range(0, w, 2)) | (1 << (w - 1))
            for i in odd:
                if random.random() < 0.5: x |= 1 << i
            cnt += 1; bad += step(T, 3, step(T, 3, x)) != x
    print("members of E up to width 36 sampled: %d, not two-periodic: %d" % (cnt, bad))
    rng = random.Random(7); bad = 0
    for _ in range(4000):
        x = rng.getrandbits(rng.randrange(40, 400)) | 1
        y = step(T, 3, x)
        bad += (not inE(x)) and not D(y) < D(x)
    print("4,000 random starts of 40 to 400 bits: (b) failures", bad)
    cmpv = lambda p, q: EQ if p == q else (LT if p < q else GT)
    mism = sum(1 for x in range(1, 1 << 16) if verdict_by_walk(x) != cmpv(D(step(T, 3, x)), D(x)))
    print("automaton verdict against direct comparison below 2^16: mismatches", mism)
    n, t, fails = automaton()
    print("product automaton: %d states, %d terminal states, failing terminals: %d" % (n, t, len(fails)))


if __name__ == "__main__":
    main()
