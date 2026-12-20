"""Independent rebuild of PR 19's kernel-checked simulation (board 2026-12-20 19:19 UTC).

PR 19 (commit 8ab54e5) proves the seven-value step by a 9,890-row table:
eleven copies of the first reader run in a line, each feeding F(F(input))
to the next, and a line is dropped as soon as a reader enters its
rejecting sink (state 5).  This script rebuilds the same simulation with
its own transducer for F (derived from the scalar recurrence, see
chain_17169_independent.py), explores every reachable line, and checks:

  * every reachable line that accepts at end of input carries a label
    accepted by the minimal DFA of {0,15,27,30,54,60,108};
  * all seven values are accepted (so the inclusion is not vacuous);
  * state 5 of the first reader is a rejecting sink.

Usage:  python3 -B claude/review/checks/cascade_17169_independent.py /path/to/PR19/lean/SmallMachine17169First.lean
"""
import sys

sys.path.insert(0, "claude/review/checks")
from chain_17169_independent import (  # noqa: E402
    SEVEN, f_flush, f_step, finite_set_dfa, parse_first)

N = 11


def feed_line(e, line, bits):
    """Feed bits to cell 0; each cell passes F(F(.)) output on. None = rejected."""
    cells = list(line)
    pending = list(bits)
    for k in range(N):
        q, s1, s2 = cells[k]
        out = []
        for b in pending:
            q = e[q][b]
            if q == 5:
                return None
            s1, o1 = f_step(s1, b)
            for c in o1:
                s2, o2 = f_step(s2, c)
                out.extend(o2)
        cells[k] = (q, s1, s2)
        pending = out
    return tuple(cells)


def accepts_at_end(e, line):
    """End of input: each cell flushes its two transducers into the next cell."""
    pending = []
    for k in range(N):
        q, s1, s2 = line[k]
        out = []
        for b in pending:
            q = e[q][b]
            if q == 5:
                return False
            s1, o1 = f_step(s1, b)
            for c in o1:
                s2, o2 = f_step(s2, c)
                out.extend(o2)
        for c in f_flush(s1):
            s2, o2 = f_step(s2, c)
            out.extend(o2)
        out.extend(f_flush(s2))
        if not e[q][2]:
            return False
        pending = out
    return True


def main():
    e = parse_first(sys.argv[1])
    print("state 5 is a rejecting sink:", e[5] == (5, 5, False))
    last = finite_set_dfa(SEVEN)
    start = (tuple((0, 0, 0) for _ in range(N)), 0)
    seen, todo, bad, accepting = {start}, [start], 0, 0
    while todo:
        line, lab = todo.pop()
        if accepts_at_end(e, line):
            accepting += 1
            if not last[lab][2]:
                bad += 1
        for b in (0, 1):
            nxt = feed_line(e, line, (b,))
            if nxt is None:
                continue
            t = (nxt, last[lab][b])
            if t not in seen:
                seen.add(t)
                todo.append(t)
    print("reachable (line, label) pairs: %d; accepting at end: %d; accepting with a label outside the seven: %d"
          % (len(seen), accepting, bad))

    def accepted(y):
        line = start[0]
        while y:
            y, b = divmod(y, 2)
            line = feed_line(e, line, (b,))
            if line is None:
                return False
        return accepts_at_end(e, line)
    print("each of the seven values accepted:", all(accepted(v) for v in SEVEN),
          "| accepted values below 2^16:", [y for y in range(1 << 16) if accepted(y)])


if __name__ == "__main__":
    main()
