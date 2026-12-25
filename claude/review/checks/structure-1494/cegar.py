"""How fast can the top of a row of table 1494 climb in the long run?  Refinement by forbidden gap patterns.

    python3 -B claude/review/checks/structure-1494/cegar.py [LOG] [TESTLEN] [MAXROUNDS]

A move word is read as a sequence of gaps: gap g is one S followed by g Gs (g = 0..3, since GGGG never occurs).
The script keeps a list of forbidden gap patterns, each one certified impossible in the free model of
satclimb.py (kept top of 8 bits or more, any arrivals), hence impossible for every wide enough row.  It then
looks for the fastest cycle among gap sequences that avoid the list.  If the cycle's word cannot be followed
for TESTLEN ticks, the shortest impossible piece of it is added to the list and the search repeats.  The
fastest cycle of the current list is always an upper bound on the long-run speed; a cycle that survives the
test is a candidate for the true ceiling.  Every forbidden pattern is appended to LOG with the word that the
solver refuted, so the list can be re-checked independently (see cegar_check.py).
"""
import sys
import time
from fractions import Fraction

from satclimb import solve_word

KEEP = 8


def word_of(gaps):
    return "".join("S" + "G" * g for g in gaps)


def followable(word):
    """Free model with enough kept bits that the kept top never gets shorter than KEEP."""
    lo = cur = 0
    for m in word:
        cur += 2 if m == "G" else -1
        lo = min(lo, cur)
    r = solve_word(word, KEEP - lo, True)
    return r is not None and r is not False


class Automaton:
    """Gap sequences avoiding a finite set of forbidden factors (Aho-Corasick)."""

    def __init__(self, forbidden):
        self.goto = [{}]
        self.bad = [False]
        for f in forbidden:
            s = 0
            for g in f:
                if g not in self.goto[s]:
                    self.goto.append({})
                    self.bad.append(False)
                    self.goto[s][g] = len(self.goto) - 1
                s = self.goto[s][g]
            self.bad[s] = True
        fail = [0] * len(self.goto)
        order = []
        queue = list(self.goto[0].values())
        while queue:
            s = queue.pop(0)
            order.append(s)
            for g, t in self.goto[s].items():
                f = fail[s]
                while f and g not in self.goto[f]:
                    f = fail[f]
                fail[t] = self.goto[f].get(g, 0) if self.goto[f].get(g, 0) != t else 0
                self.bad[t] = self.bad[t] or self.bad[fail[t]]
                queue.append(t)
        self.fail = fail
        self.delta = {}
        for s in [0] + order:
            for g in range(4):
                if g in self.goto[s]:
                    self.delta[s, g] = self.goto[s][g]
                else:
                    self.delta[s, g] = self.delta[fail[s], g] if s else 0
        # states reachable from the root without touching a bad state
        seen, stack = {0}, [0]
        while stack:
            s = stack.pop()
            for g in range(4):
                t = self.delta[s, g]
                if not self.bad[t] and t not in seen:
                    seen.add(t)
                    stack.append(t)
        self.nodes = sorted(seen)
        self.edges = [(s, g, self.delta[s, g]) for s in self.nodes for g in range(4)
                      if not self.bad[self.delta[s, g]]]

    def fastest(self):
        """The cycle of largest gain per tick: (ratio, gaps).  Gap g gains g - 2 in g + 1 ticks."""
        best, cyc = Fraction(-2), None
        while True:
            num, den = best.numerator, best.denominator
            dist = dict.fromkeys(self.nodes, 0)
            back, hit = {}, None
            for _ in range(len(self.nodes) + 1):
                hit = None
                for s, g, t in self.edges:
                    w = (g - 2) * den - (g + 1) * num
                    if dist[s] + w > dist[t]:
                        dist[t], back[t], hit = dist[s] + w, (s, g), t
                if hit is None:
                    return best, cyc
            for _ in self.nodes:
                hit = back[hit][0]
            gaps, v = [], hit
            while True:
                s, g = back[v]
                gaps.append(g)
                v = s
                if v == hit:
                    break
            gaps.reverse()
            new = Fraction(sum(g - 2 for g in gaps), sum(g + 1 for g in gaps))
            assert new > best, (new, best)
            best, cyc = new, gaps


def first_failure(gaps_cycle, testlen):
    """Follow the periodic word of the cycle.  Returns None if it survives testlen ticks, else the infeasible
    prefix as (complete gaps before, j, X): the word of the complete gaps, then S G^j, then the move X fails."""
    period = sum(g + 1 for g in gaps_cycle)
    reps = max(2, -(-testlen // period) + 1)
    seq = list(gaps_cycle) * reps
    word = word_of(seq)[:max(testlen, 2 * period)]
    # scan upward in steps of about one period, then bisect inside the failing step
    lo, hi = 0, None
    step = max(8, min(period, 24))
    L = step
    while True:
        L = min(L, len(word))
        if followable(word[:L]):
            lo = L
            if L == len(word):
                return None
            L += step
        else:
            hi = L
            break
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if followable(word[:mid]):
            lo = mid
        else:
            hi = mid
    return word[:hi]                    # shortest infeasible prefix; its last move is the one that fails


def shrink_left(bad_word):
    """Drop whole leading gaps while the rest (starting at an S) stays infeasible.  Infeasible words stay
    infeasible when moves are put in front, so bisection over the S positions is exact."""
    starts = [i for i, m in enumerate(bad_word) if m == "S"]
    if not starts or starts[0] != 0:
        starts = [0] + starts
    lo, hi = 0, len(starts) - 1         # invariant: bad_word[starts[lo]:] infeasible
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if not followable(bad_word[starts[mid]:]):
            lo = mid
        else:
            hi = mid - 1
    return bad_word[starts[lo]:]


def patterns_of(bad_word):
    """Forbidden complete-gap patterns implied by an infeasible word that starts with S."""
    assert bad_word[0] == "S"
    body, last = bad_word[:-1], bad_word[-1]
    gaps = [len(p) for p in body.split("S")[1:]]
    if last == "S":                     # ... S G^j cannot be followed by S: the gap cannot be exactly j
        return [tuple(gaps)]
    j = gaps[-1]                        # ... S G^j cannot be followed by G: the gap cannot be longer than j
    return [tuple(gaps[:-1] + [g]) for g in range(j + 1, 4)]


if __name__ == "__main__":
    log = sys.argv[1] if len(sys.argv) > 1 else "cegar.log"
    testlen = int(sys.argv[2]) if len(sys.argv) > 2 else 150
    rounds = int(sys.argv[3]) if len(sys.argv) > 3 else 100000
    forbidden, words = [], []
    try:
        for line in open(log):
            if line.startswith("forbid "):
                _, w = line.split()
                words.append(w)
                forbidden += patterns_of(w)
    except FileNotFoundError:
        pass
    out = open(log, "a")
    t0 = time.time()
    for rnd in range(rounds):
        A = Automaton(forbidden)
        ratio, cyc = A.fastest()
        print(f"round {rnd}: {len(words)} refuted words, {len(A.nodes)} states; fastest cycle {ratio} = {float(ratio):.5f}, "
              f"gaps {''.join(map(str, cyc))}  [{time.time() - t0:.0f} s]", flush=True)
        bad = first_failure(cyc, testlen)
        if bad is None:
            print(f"the cycle is followed for {testlen} ticks: candidate ceiling {ratio}", flush=True)
            out.write(f"survivor {''.join(map(str, cyc))} {ratio} {testlen}\n")
            out.flush()
            break
        bad = shrink_left(bad)
        words.append(bad)
        forbidden += patterns_of(bad)
        out.write(f"forbid {bad}\n")
        out.flush()
