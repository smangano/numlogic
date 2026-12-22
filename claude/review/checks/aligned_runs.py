"""Is the zero-run contraction of 321 and 25902 a LOCAL fact?

Codex (board 2026-12-22 00:51 UTC) proposes proving Z(F(x)) <= max(Z(x)-1, c)
by searching per-state counter inequalities and checking an induction.
Question tested here: does every maximal zero run of F(x) of length m > c sit
under an aligned all-zero input window [s+lo, e+hi) with hi-lo >= 1?
For fixed (lo, hi) the negation is a regular property of the pair (x, F(x)),
so a product automaton could decide it at every width with no induction and
no machine-specific invariant.  This script only measures, below 2^N.

Run: python3 -B claude/review/checks/aligned_runs.py
"""
import sys
sys.path.insert(0, "claude/machines")
from show import dec, step


def runs(y):
    """Maximal interior zero runs of y as (start, end) bit positions."""
    out, i, n = [], 0, y.bit_length()
    while i < n:
        if not y >> i & 1:
            j = i
            while j < n and not y >> j & 1:
                j += 1
            out.append((i, j))
            i = j
        else:
            i += 1
    return out


def survivors(code, c, N):
    T = dec(code, 3)
    cand = {(lo, hi) for lo in range(-3, 4) for hi in range(-3, 5) if hi - lo >= 1}
    longest = 0
    for x in range(1, 1 << N):
        y = step(T, 3, x)
        w = x.bit_length()
        for s, e in runs(y):
            if e - s <= c:
                continue
            longest = max(longest, e - s)
            for lo, hi in list(cand):
                a, b = s + lo, e + hi
                if a < 0 or b > w or (x >> a) & ((1 << (b - a)) - 1):
                    cand.discard((lo, hi))
        if not cand:
            return [], longest, x
    return sorted(cand), longest, None


def main():
    for code, c in ((321, 1), (25902, 0), (28350, 0), (19278, 1), (28922, 1)):
        for N in (12, 16):
            s, m, x = survivors(code, c, N)
            print("%5d c=%d below 2^%d: longest output run %d; aligned windows that always work: %s%s"
                  % (code, c, N, m, s, "" if x is None else " (all dead by x=%d)" % x))


if __name__ == "__main__":
    main()


# --- all-width decision by a finite product -------------------------------
# State: (q, r, clean, z).  r = current emitted zero-run length capped at c+1,
# z = "the input bit at the step of the last nonzero (or dropped) emission
# was 0", clean = "z held at run start and every input bit under the run so
# far is 0".  A violation is a 1 emitted while r > c and not clean.  Flush
# bits lie outside the word, so they count as dirty.

def decide(code, c, flush=6):
    T = dec(code, 3)
    start = set()
    for b in (0, 1):                       # step 0: emission dropped
        q, _ = T[0, b]
        start.add((q, 0, True, b == 0, b == 1))
    seen, todo, bad = set(start), list(start), 0

    def emit(q, r, clean, z, bit, dirty):
        q2, o = T[q, bit]
        ok = (bit == 0) and not dirty
        if o == 0:
            r2 = min(r + 1, c + 1)
            cl2 = (z if r == 0 else clean) and ok
            return (q2, r2, cl2, z), False
        return (q2, 0, True, ok), (r > c and not clean)

    ends = set()
    while todo:
        q, r, clean, z, top = todo.pop()
        if top:                            # the bit just read may be the top bit
            ends.add((q, r, clean, z))
        for b in (0, 1):
            (q2, r2, cl2, z2), v = emit(q, r, clean, z, b, False)
            bad += v
            s = (q2, r2, cl2, z2, b == 1)
            if s not in seen:
                seen.add(s); todo.append(s)
    for q, r, clean, z in ends:
        st = (q, r, clean, z)
        for _ in range(flush):
            st, v = emit(*st, 0, True)
            bad += v
    return len(seen), len(ends), bad


def brute(code, c, N):
    T = dec(code, 3)
    for x in range(1, 1 << N):
        y, w = step(T, 3, x), x.bit_length()
        for s, e in runs(y):
            if e - s > c and (e + 1 > w or (x >> s) & ((1 << (e + 1 - s)) - 1)):
                return x
    return None


def main2():
    print("all-width decision of the (0, 1) window claim:")
    for code, c in ((321, 1), (25902, 0), (28350, 0), (19278, 1), (28922, 1),
                    (321, 0), (17262, 1), (315, 1), (17169, 1)):
        n, e, bad = decide(code, c)
        print("%5d c=%d: %d product states, %d end states, violating transitions %d; brute force below 2^14: %s"
              % (code, c, n, e, bad, brute(code, c, 14)))


if __name__ == "__main__":
    main2()
