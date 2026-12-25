"""Longest stay on a periodic move word for every exact width in a range (table 1494, exact model of satclimb.py).

    python3 -B qwidth.py PERIOD LO HI [STEP]        e.g.  python3 -B qwidth.py SGGSGGSGGGSGGGSGGG 21 44     (about 2 min)
    python3 -B qwidth.py check LOGFILE [LO HI]      re-prove the upper bounds of a log with a second solver (Glucose 4)
    python3 -B qwidth.py replay LOGFILE             replay every witness of a log with a plain tick, no solver (1 s)

For each width the answer is the largest L such that some input of exactly that width makes the first L moves of
PERIOD repeated.  Followed words are closed under prefixes, so galloping by whole periods and then bisecting is exact.
Every witness is replayed by direct simulation inside solve_word (an assert); the upper bound is an UNSAT answer of
CaDiCaL 1.5.3.  Widths 45 to 56 took 34 s to 19 min each on one core; the log of the run is qwidth-1494.log.
"""
import sys, time, re
from satclimb import solve_word, build_word
from pysat.solvers import Glucose4


def longest(per, width):
    P = len(per)
    word = per * 60
    good, wit, L = 0, None, P
    while True:                                   # gallop by whole periods
        got = solve_word(word[:L], width)
        if got is None or got is False:
            break
        good, wit = L, got
        L += P
    a, b = good, L - 1                            # the answer lies in [a, b]
    while a < b:
        mid = (a + b + 1) // 2
        got = solve_word(word[:mid], width)
        if got is None or got is False:
            b = mid - 1
        else:
            a, wit = mid, got
    return a, wit


def tick(x):
    q = y = i = 0
    n = x.bit_length()
    while i < n or q:
        b = (x >> i) & 1
        o = b if q == 0 else 1 - b
        y |= o << i
        q = 0 if o == 0 else (q + 1) % 3
        i += 1
    return y >> 1


def replay(logfile):
    per, rows = None, []
    for line in open(logfile):
        if line.startswith("word "):
            per = line.split()[1]
        m = re.match(r"width (\d+): followed for (\d+) ticks, gain (-?\d+), witness (\S+)", line)
        if not m:
            continue
        n, L, g, wit = int(m.group(1)), int(m.group(2)), int(m.group(3)), m.group(4)
        if wit == "None":
            assert L == 0
            continue
        x = int(wit, 16)
        assert x.bit_length() == n
        ok = peak = 0
        for t in range(L + 1):
            y = tick(x)
            if ("G" if y.bit_length() > x.bit_length() else "S") != per[t % len(per)]:
                break
            ok, x = ok + 1, y
            peak = max(peak, x.bit_length() - n)
        assert ok == L and x.bit_length() - n == g, (n, ok, L)
        rows.append((n, L, g, peak))
    print(f"{len(rows)} witnesses follow the word for exactly the logged number of ticks")
    r, n, L, p = max((p / n, n, L, p) for n, L, g, p in rows)
    print(f"largest peak gain relative to the width: {p}/{n} = {r:.2f} (width {n}, {L} ticks)")
    r, n, L = max((L / n, n, L) for n, L, g, p in rows)
    print(f"largest stay relative to the width: {L}/{n} = {r:.2f}")
    n, L, g, p = rows[-1]
    print(f"width {n}: {L} ticks, peak gain {p}, gain at the end {g}")


def main():
    if sys.argv[1] == "replay":
        replay(sys.argv[2]); return
    if sys.argv[1] == "check":
        lo = int(sys.argv[3]) if len(sys.argv) > 3 else 0
        hi = int(sys.argv[4]) if len(sys.argv) > 4 else 10 ** 9
        per = None
        t0 = time.time()
        for line in open(sys.argv[2]):
            if line.startswith("word "):
                per = line.split()[1]
            m = re.match(r"width (\d+): followed for (\d+) ticks", line)
            if not m:
                continue
            width, L = int(m.group(1)), int(m.group(2))
            if not lo <= width <= hi:
                continue
            made = build_word((per * 60)[:L + 1], width, False)
            if made is None:
                verdict = "no model needed"
            else:
                with Glucose4(bootstrap_with=made[0].clauses) as s:
                    verdict = "SATISFIABLE: the log is wrong" if s.solve() else "unsatisfiable again"
            print(f"width {width}: {L + 1} ticks: {verdict}  [{time.time()-t0:.0f} s]", flush=True)
        return
    per, lo, hi = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    step = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    word = per * 60
    print("word", per, flush=True)
    t0 = time.time()
    for width in range(lo, hi + 1, step):
        a, wit = longest(per, width)
        gain = sum(1 if m == "G" else -2 for m in word[:a])
        print(f"width {width}: followed for {a} ticks, gain {gain}, witness {hex(wit) if wit else None}  [{time.time()-t0:.0f} s]", flush=True)


if __name__ == "__main__":
    main()
