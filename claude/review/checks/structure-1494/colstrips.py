"""The top of a row of 1494 read off its column words (notes/1494-columns.md, Section 4).

    python3 -B colstrips.py orbit [HEX [UPTO]]     waits of the record climber (default 0xcc431e79725be3, to column 290)
    python3 -B colstrips.py prefixes M             prefixes of M letters that keep the top on Q (M = 30: 5 s)

Take the word of column c from its first letter other than A (the tick at which the top first reaches the column).
The cell of a column above the input holds 0, so the word of column c+1 is the image of the word of column c with
its leading A removed.  The number of leading A of the image is the wait: the number of ticks between the first
arrival at column c and at column c+1.  The first m letters of the image depend only on the first m letters, so
the waits of the next k columns are a function of the first (sum of those waits) + 3 letters of the word.
The wait is 0 if the word starts with B, 1 if it starts with C A, 2 if it starts with C B B.
Q = SGG SGG SGGG SGGG SGGG (18 ticks, 21 columns) is the wait pattern 1 0 2 1 0 2 1 0 1 0 2 1 0 1 0 2 1 0 1 0 2.
"""
import sys

A, B, C = 0, 1, 2
SEND = ((A, C, A), (B, A, A))
QWAITS = [1, 0, 2, 1, 0, 2, 1, 0, 1, 0, 2, 1, 0, 1, 0, 2, 1, 0, 1, 0, 2]


def cell(word, bit):
    out = []
    for s in word:
        out.append(SEND[bit][s])
        bit ^= (s != A)
    return out


def lead(word):
    return next((i for i, s in enumerate(word) if s != A), len(word))


def mode_orbit():
    x = int(sys.argv[2], 16) if len(sys.argv) > 2 else 0xCC431E79725BE3
    upto = int(sys.argv[3]) if len(sys.argv) > 3 else 290
    n = x.bit_length()
    w, first, wrong = [A], [], 0
    for c in range(upto + 1):
        if c >= n:
            k = lead(w)
            first.append(k)
            body = w[k:]
            if len(first) > 1:                              # check the three shapes against the wait just made
                wait, old = first[-1] - first[-2], prev
                shape = 0 if old[:1] == [B] else 1 if old[:2] == [C, A] else 2 if old[:3] == [C, B, B] else None
                wrong += (shape is not None and shape != wait) or (shape is None and wait < 3)
            prev = body
        w = cell(w, (x >> c) & 1 if c < n else 0) + [A]
    waits = [first[i + 1] - first[i] for i in range(len(first) - 1)]
    print(f"input {x:#x} ({n} bits): waits between first arrivals at successive columns, from column {n}")
    for i in range(0, len(waits), 21):
        row = waits[i:i + 21]
        print("  column %3d: %s%s" % (n + i, " ".join(map(str, row)), "   = Q" if row == QWAITS else ""))
    print("shape of the word against its wait (B: 0, CA: 1, CBB: 2, otherwise 3 or more): mismatches", wrong)


def follows(word):
    """False as soon as the known prefix contradicts the waits of Q; the unknown tail is never consulted."""
    k = 0
    while True:
        want = QWAITS[k % 21]
        img = cell(word, 0)
        l = lead(img)
        if l == len(img):
            return l <= want
        if l != want:
            return False
        word = img[l:]
        k += 1


def obeys(word):
    last = None
    for t, s in enumerate(word):
        if s != A:
            if last is not None and (t - last) % 3 != s:
                return False
            last = t
    return True


def mode_prefixes():
    M = int(sys.argv[2])
    level = [w for w in ([B], [C]) if follows(w)]
    for m in range(2, M + 1):
        level = [w + [s] for w in level for s in (A, B, C) if obeys(w + [s]) and follows(w + [s])]
        if m % 3 == 0 or m == M:
            print(f"length {m:2d}: {len(level):8d} prefixes obey the gap rule and never leave Q", flush=True)


if __name__ == "__main__":
    {"orbit": mode_orbit, "prefixes": mode_prefixes}[sys.argv[1]]()
