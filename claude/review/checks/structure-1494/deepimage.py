"""How many different beginnings can a column word have k columns above the input?  (notes/1494-columns.md, 11.6)

    python3 -B deepimage.py N KMAX          e.g.  python3 -B deepimage.py 16 10     (15 s)

Take all rule words of N letters, apply the zero cell k times, strip the leading A's and keep the first m letters
(only when they lie inside the N known letters, so a count is exact for words of any greater length; a count
that this cuts short at large k is too small).  If the top were forced far above the input, the counts would
stop growing with m.  They do not: about 11, 32, 76 beginnings of 4, 6 and 8 letters at every depth."""
import sys
SEND = ((0, 2, 0), (1, 0, 0))
def rule_words(n):
    out = []
    def rec(w, last):
        if len(w) == n: out.append(tuple(w)); return
        t = len(w)
        rec(w + [0], last)
        if last is None: rec(w + [1], t); rec(w + [2], t)
        else:
            g = (t - last) % 3
            if g: rec(w + [g], t)
    rec([], None)
    return out
def cell0(w):
    b = 0; o = []
    for x in w:
        o.append(SEND[b][x])
        if x: b ^= 1
    return tuple(o)
n = int(sys.argv[1]); kmax = int(sys.argv[2]); ms = [4, 6, 8, 10, 12]
cur = set(rule_words(n))
print("n", n, "rule words", len(cur))
for k in range(kmax + 1):
    row = []
    for m in ms:
        s = set()
        for w in cur:
            a = next((t for t in range(n) if w[t]), None)
            if a is not None and a + m <= n: s.add(w[a:a + m])
        row.append(len(s))
    print("k", k, "distinct words", len(cur), "beginnings of length", dict(zip(ms, row)))
    cur = set(cell0(w) for w in cur)
