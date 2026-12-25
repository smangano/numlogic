"""Replay one rule word on the fastest pattern Q (notes/1494-columns.md, Sections 5 to 7 and 11).

    python3 -B qword.py WORD            e.g.  python3 -B qword.py CACAAAACBACAAAACACACBACBACACACACACAA

The word is the sequence of scanner states at one column, tick 0 first.  All cells above start at 0.  After the last
letter the bottom arrives: letter A enters one column higher each tick.  Written independently of qmerge.c and
qstay.c (plain lists, no merging).  Prints whether the word obeys the gap rule, the ticks at which the first state
other than A reaches each higher column, and the stay.  The waits between those arrivals must follow
Q = 1 0 2 1 0 2 1 0 1 0 2 1 0 1 0 2 1 0 1 0 2.  The stay is one more than the number of ticks before they stop
doing so: the tables of Section 7 count ticks of an input, and the word of an input starts at its tick 1."""
import sys
QW = [1, 0, 2, 1, 0, 2, 1, 0, 1, 0, 2, 1, 0, 1, 0, 2, 1, 0, 1, 0, 2]
OUT = {(0, 'A'): 'A', (0, 'B'): 'C', (0, 'C'): 'A', (1, 'A'): 'B', (1, 'B'): 'A', (1, 'C'): 'A'}
def gap_rule(word):
    last = None
    for t, x in enumerate(word):
        if x == 'A': continue
        if last is not None and 'ABC'[(t - last) % 3] != x: return False
        last = t
    return word[0] != 'A'
def stay(word, limit=100000):
    bit = {}                       # column -> bit of the cell that turns that column's word into the next one
    arrive = {0: 0}                # column -> tick of its first state other than A (column 0 is the word's own)
    top = 0
    for t in range(limit):
        col = 0 if t < len(word) else t - len(word) + 1
        x = word[t] if t < len(word) else 'A'
        hi = max([c for c in bit if bit[c]], default=-1)
        while True:
            if col > top:
                if x == 'A': break
                if col != top + 1 or t - arrive[top] != QW[top % 21]: return t, arrive   # arrives too early
                top = col; arrive[col] = t
            b = bit.get(col, 0)
            y = OUT[(b, x)]
            if x != 'A': bit[col] = b ^ 1
            x = y; col += 1
            if x == 'A' and col > hi and col > top: break
        if t - arrive[top] >= QW[top % 21]: return t, arrive                              # next arrival is overdue
    return limit, arrive
if __name__ == "__main__":
    w = sys.argv[1].strip().upper()
    s, arrive = stay(w)
    cols = sorted(arrive)
    waits = [arrive[c + 1] - arrive[c] for c in cols[:-1]]
    print("letters", len(w), " gap rule", "ok" if gap_rule(w) else "VIOLATED", " columns reached", len(cols) - 1, " stay", s + 1, "ticks")
    print("waits", "".join(map(str, waits)))
