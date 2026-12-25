"""Exact questions about the first ticks of table 1494, decided by a SAT solver (needs `pip install python-sat`).

    python3 -B claude/review/checks/structure-1494/satclimb.py selftest          about 40 s
    python3 -B claude/review/checks/structure-1494/satclimb.py word WORD WIDTH [free]
    python3 -B claude/review/checks/structure-1494/satclimb.py rhythm WIDTH... [free]
    python3 -B claude/review/checks/structure-1494/satclimb.py rhythmrange LO HI
    python3 -B claude/review/checks/structure-1494/satclimb.py gain T WIDTH [free]
    python3 -B claude/review/checks/structure-1494/satclimb.py atleast T WIDTH GAIN [free]

WORD is a chronological move word over G (width +1) and S (width -2).  Two models:

  exact (default)  The row has exactly WIDTH bits.  The scan starts at its lowest bit in state A and the lowest
                   output bit is dropped.  The answer is about all inputs of that width and nothing else.  A
                   satisfying assignment is decoded to the input and replayed with the plain tick.
  free             Only the top WIDTH bits of a wider row are kept, above a cut that is fixed in space, and at
                   every tick the scan may arrive at the cut in any of its three states.  For T ticks every row
                   of width at least WIDTH + T behaves like one of these, so what is impossible here is
                   impossible for every such row, whatever lies below the cut.

`word` reports the longest prefix of WORD that some row follows; `rhythm` does that for the four phases of the
periodic word GGGS; `gain` reports the largest gain in width after exactly T ticks with a witness move word;
`atleast` asks one question (is a gain of GAIN or more possible after T ticks) of two different solvers.
"""
import itertools
import sys
import time

from pysat.solvers import Cadical153, Glucose4


def F(x):
    q, i, out = 0, 0, 0
    while x >> i or q:
        b = (x >> i) & 1
        if q == 0:
            o, q = b, 1 if b else 0
        else:
            o = b ^ 1
            q = 2 if q == 1 and o else 0
        out |= o << i
        i += 1
    return out >> 1


def moves_of(x, T):
    w = []
    for _ in range(T):
        y = F(x)
        d = y.bit_length() - x.bit_length()
        w.append("G" if d == 1 else "S" if d == -2 else "?")
        x = y
    return "".join(w)


class Builder:
    def __init__(self):
        self.n = 1                  # variable 1 is the constant True
        self.clauses = [[1]]

    def new(self):
        self.n += 1
        return self.n

    def add(self, *lits):
        c = []
        for l in lits:
            if l == 1:
                return
            if l != -1:
                c.append(l)
        self.clauses.append(c)

    def cell(self, x, qa, qb, qc):
        """One scanned cell with input bit x and scanner state (qa, qb, qc), one-hot: returns the output bit and
        the next state.  Output = x in state A, else not x; next state A after output 0, else the successor."""
        y, na, nb, nc = self.new(), self.new(), self.new(), self.new()
        self.add(-qa, -x, y); self.add(-qa, x, -y); self.add(qa, -x, -y); self.add(qa, x, y)
        self.add(-y, -qa, nb); self.add(-nb, y); self.add(-nb, qa)
        self.add(-y, -qb, nc); self.add(-nc, y); self.add(-nc, qb)
        self.add(y, na); self.add(-qc, na); self.add(-na, -y, qc)
        return y, na, nb, nc

    def start(self, free):
        if not free:
            return 1, -1, -1
        a, b, c = self.new(), self.new(), self.new()
        self.add(a, b, c); self.add(-a, -b); self.add(-a, -c); self.add(-b, -c)
        return a, b, c


def build_word(word, width, free=False):
    """Some row of this width (exact) or some kept top of this many bits (free) follows `word`.  The lengths of
    all rows are fixed by the word, so the top bit of every row is a constant.  Returns None when a row would
    become too short (the free model has no restart below the cut: use at least two kept bits)."""
    lens = [width]
    for m in word:
        lens.append(lens[-1] + ((2 if m == "G" else -1) if free else (1 if m == "G" else -2)))
    if min(lens[:-1]) < 1 or lens[-1] < (1 if free else 0):
        return None
    B = Builder()
    row = [B.new() for _ in range(width - 1)] + [1]
    first = row
    for t, m in enumerate(word):
        qa, qb, qc = B.start(free)
        ys = []
        for i in range(lens[t] - 1):
            y, qa, qb, qc = B.cell(row[i], qa, qb, qc)
            ys.append(y)
        if m == "G":                # the top bit is read in state A: the scan writes 1 there and two more above
            B.add(qa)
            nxt = ys + [1, 1, 1]
        else:                       # read in state B or C: the top bit is erased, the bit below it is the new top
            B.add(-qa)
            nxt = ys
            if nxt:
                B.add(nxt[-1])
        row = nxt if free else nxt[1:]
        assert len(row) == lens[t + 1]
    return B, first


def solve_word(word, width, free=False):
    made = build_word(word, width, free)
    if made is None:
        return None
    B, first = made
    with Cadical153(bootstrap_with=B.clauses) as s:
        if not s.solve():
            return False
        model = set(l for l in s.get_model() if l > 0)
    x = sum(1 << i for i, v in enumerate(first) if v in model)
    if not free:
        assert x.bit_length() == width and moves_of(x, len(word)) == word, "decoded input does not replay"
    return x


def longest_prefix(word, width, free=False):
    """Largest L such that the first L moves of `word` are followed, with a witness (the followed words are
    closed under prefixes, so bisection is exact)."""
    lo, hi, wit = 0, len(word), None
    while lo < hi:
        mid = (lo + hi + 1) // 2
        got = solve_word(word[:mid], width, free)
        if got is None or got is False:
            hi = mid - 1
        else:
            lo, wit = mid, got
    return lo, wit


def build_gain(T, width, gain, free=False):
    """Some row of this width (exact) or some kept top (free) is at least `gain` wider after exactly T ticks.
    Columns are fixed in space: the row of tick t starts at column t (exact) or at column 0 (free), and a gain g
    puts the top bit at column width - 1 + T + g.  Returns the builder and the variables of all rows."""
    B = Builder()
    cols = width + 2 * T + 2
    row = [B.new() for _ in range(width - 1)] + [1] + [-1] * (cols - width)
    rows = [row]
    for t in range(T):
        qa, qb, qc = B.start(free)
        nxt = [-1] * cols
        for c in range(0 if free else t, cols):
            if row[c] == -1 and qa == 1:        # constant zero read in constant state A
                continue
            y, qa, qb, qc = B.cell(row[c], qa, qb, qc)
            if free or c > t:
                nxt[c] = y
        row = nxt
        rows.append(row)
    need = width - 1 + T + gain
    lits = [row[c] for c in range(max(need, 0), cols) if row[c] != -1]
    B.add(*lits) if lits else B.add(-1)
    return B, rows


def solve_gain(T, width, gain, free=False, solver=Cadical153):
    """False, or the move word of a witness (for the exact model: the pair (input, word), replayed)."""
    B, rows = build_gain(T, width, gain, free)
    with solver(bootstrap_with=B.clauses) as s:
        if not s.solve():
            return False
        model = set(l for l in s.get_model() if l > 0)
    tops = [max((c for c, v in enumerate(row) if v == 1 or v in model), default=-1) for row in rows]
    word = "".join("G" if b - a == 2 else "S" if b - a == -1 else "?" for a, b in zip(tops, tops[1:]))
    if free:
        return word
    x = sum(1 << i for i, v in enumerate(rows[0][:width]) if v == 1 or v in model)
    y = x
    for _ in range(T):
        y = F(y)
    assert x.bit_length() == width and y.bit_length() >= width + gain, "decoded input does not replay"
    return x, moves_of(x, T)


def max_gain(T, width, free=False, start=None):
    """Largest g with a gain of at least g after exactly T ticks, and its witness; -2T - 1 if every row is 0 by then."""
    g = -2 * T if start is None else start
    wit = solve_gain(T, width, g, free)
    while wit is False and g > -2 * T:
        g -= 1
        wit = solve_gain(T, width, g, free)
    if wit is False:
        return -2 * T - 1, None
    while g < T:
        nxt = solve_gain(T, width, g + 1, free)
        if nxt is False:
            break
        g, wit = g + 1, nxt
    return g, wit


def scan_from(bits, q):
    out = []
    for b in bits:
        if q == 0:
            o, q = b, 1 if b else 0
        else:
            o = b ^ 1
            q = 2 if q == 1 and o else 0
        out.append(o)
    while q:
        out.append(1)
        q = 2 if q == 1 else 0
    while out and not out[-1]:
        out.pop()
    return tuple(out)


def selftest():
    bad = 0
    # exact model against direct enumeration of all inputs
    for width in range(1, 13):
        seen, best = set(), {}
        for x in range(1 << (width - 1), 1 << width):
            w, y = "", x
            for t in range(1, 8):
                if y == 0:
                    break
                z = F(y)
                w += "G" if z.bit_length() > y.bit_length() else "S"
                y = z
                seen.add(w)
            y = x
            for t in range(1, 8):
                y = F(y)
                if y:                           # a row that has reached zero has no top bit: not counted
                    best[t] = max(best.get(t, -2 * t - 1), y.bit_length() - width)
        for T in range(1, 8):
            for word in map("".join, itertools.product("GS", repeat=T)):
                got = solve_word(word, width)
                if (got is not None and got is not False) != (word in seen):
                    bad += 1
                    print("MISMATCH exact word", width, word, got)
            g, _ = max_gain(T, width)
            if g != best.get(T, -2 * T - 1):
                bad += 1
                print("MISMATCH exact gain", width, T, g, best.get(T))
    print("exact model against all inputs of widths 1 to 12, every word and every largest gain up to 7 ticks:",
          "pass" if not bad else f"{bad} mismatches", flush=True)
    # free model against a plain enumeration of the same model
    bad2 = 0
    for k in (1, 2, 3, 4, 5):
        words = {low + (1,): {""} for low in itertools.product((0, 1), repeat=k - 1)}
        for T in range(1, 11):
            nxt = {}
            for c, ws in words.items():
                for q in (0, 1, 2):
                    o = scan_from(c, q)
                    d = len(o) - len(c)
                    m = "G" if d == 2 else "S" if d == -1 else "?"
                    nxt.setdefault(o, set()).update(w + m for w in ws)
            words = nxt
            best = max((len(c) for c in words if c), default=None)
            want = best - k - T if best is not None else -2 * T - 1
            got, _ = max_gain(T, k, True)
            if got != want:
                bad2 += 1
                print("MISMATCH free gain", k, T, got, want)
            if T <= 8:
                allw = set().union(*words.values())
                for w in map("".join, itertools.product("GS", repeat=T)):
                    lens = [k]
                    for m in w:
                        lens.append(lens[-1] + (2 if m == "G" else -1))
                    if min(lens) < 1:           # the word model has no restart below the cut
                        continue
                    r = solve_word(w, k, True)
                    if (r is not None and r is not False) != (w in allw):
                        bad2 += 1
                        print("MISMATCH free word", k, w, r)
    print("free model against a plain enumeration (1 to 5 kept bits, gains to 10 ticks, words to 8):",
          "pass" if not bad2 else f"{bad2} mismatches", flush=True)
    # the free model with one kept bit is the adversary of glider_adversary.py: 45, 44, 46 ticks for these phases
    got = [longest_prefix((("GGSG" * 40)[ph:])[:100], 1, True)[0] for ph in (0, 1, 3)]
    print("free model with one kept bit on the rhythm, phases GGSG GSGG GGGS:", *got, "(expected 45 44 46)",
          "pass" if got == [45, 44, 46] else "FAIL", flush=True)


if __name__ == "__main__":
    mode = sys.argv[1]
    free = "free" in sys.argv[2:]
    args = [a for a in sys.argv[2:] if a != "free"]
    name = "free" if free else "exact"
    t0 = time.time()
    if mode == "selftest":
        selftest()
    elif mode == "word":
        word, width = args[0], int(args[1])
        L, wit = longest_prefix(word, width, free)
        gain = word[:L].count("G") - 2 * word[:L].count("S")
        print(f"{name} width {width}: followed for {L} of {len(word)} ticks (gain {gain})"
              + (f", by x = {wit:#x}" if wit is not None and not free else "") + f"  [{time.time() - t0:.0f} s]")
    elif mode == "rhythm":
        for width in map(int, args):
            t0 = time.time()
            got = [longest_prefix((("GGSG" * 40)[ph:])[:64], width, free)[0] for ph in range(4)]
            print(f"{name} width {width}: rhythm followed for", *got, f"ticks from phases GGSG GSGG SGGG GGGS  [{time.time() - t0:.0f} s]",
                  flush=True)
    elif mode == "rhythmrange":
        lo, hi = int(args[0]), int(args[1])
        best = [(0, 0)] * 4
        for width in range(lo, hi + 1):
            got = [longest_prefix((("GGSG" * 40)[ph:])[:64], width, free)[0] for ph in range(4)]
            best = [max(b, (g, width)) for b, g in zip(best, got)]
            print(width, *got, flush=True)
        print(f"{name} widths {lo} to {hi}: longest runs", *[b[0] for b in best], "at widths", *[b[1] for b in best],
              f"(phases GGSG GSGG SGGG GGGS)  [{time.time() - t0:.0f} s]")
    elif mode == "gain":
        T, width = int(args[0]), int(args[1])
        g, wit = max_gain(T, width, free, start=T // 5)
        print(f"{name} width {width}, {T} ticks: largest gain {g} ({g / T:.4f} per tick)")
        print("  witness:", wit if free else f"x = {wit[0]:#x}, moves {wit[1]}", f" [{time.time() - t0:.0f} s]")
    elif mode == "atleast":
        T, width, gain = int(args[0]), int(args[1]), int(args[2])
        B, _ = build_gain(T, width, gain, free)
        print(f"{name} width {width}, {T} ticks, gain at least {gain}: {B.n} variables, {len(B.clauses)} clauses", flush=True)
        for sname, S in (("cadical153", Cadical153), ("glucose4", Glucose4)):
            t0 = time.time()
            with S(bootstrap_with=B.clauses) as s:
                r = s.solve()
            print(f"  {sname}: {'possible' if r else 'IMPOSSIBLE (unsatisfiable)'}  [{time.time() - t0:.0f} s]", flush=True)
