"""The gap rule for column words of 1494 (notes/1494-columns.md, Section 2).

    python3 -B colrule.py [N]        default N = 22, under 1 s

A column word lists the scan states that enter one fixed column (column = position + tick) at ticks 0, 1, 2, ...
One cell with stored bit b maps the word it receives to the word it sends (function cell); the scan start state A
is appended because the scan of tick c starts at column c.

Gap rule: if t < t' are consecutive ticks with a letter other than A, the letter at t' is B when t' - t = 1 mod 3,
C when t' - t = 2 mod 3, and t' - t is never 0 mod 3.

Checks: (1) every column word of every input, columns 1..N; (2) the cell sends, for each opener p and its closer q,
"C or A at p, B strictly between, A at q" (the pairing form used in the proof); (3) above the input the constant
kappa = (first letter other than A) - (its tick) grows by exactly 1 mod 3 per column; (4) the number of words the
rule allows, whose growth is the tribonacci constant 1.83929 (root of x^3 = x^2 + x + 1).
"""
import random
import sys

A, B, C = 0, 1, 2
SEND = ((A, C, A), (B, A, A))          # SEND[stored bit][state received] = state sent on


def cell(word, bit):
    out = []
    for s in word:
        out.append(SEND[bit][s])
        bit ^= (s != A)
    return tuple(out) + (A,)


def obeys(word):
    last = None
    for t, s in enumerate(word):
        if s != A:
            if last is not None and (t - last) % 3 != s:
                return False
            last = t
    return True


def pairing_form(word, bit):
    """What the proof says the cell sends, computed from openers and closers (without the appended A)."""
    out = [A] * len(word)
    events = [t for t, s in enumerate(word) if s != A]
    if bit:                                             # the cell starts open: B until the first closer
        first = events[0] if events else len(word)
        for t in range(first):
            out[t] = B
        events = events[1:]
    for k in range(0, len(events), 2):
        p = events[k]
        q = events[k + 1] if k + 1 < len(events) else len(word)
        if word[p] == B:
            out[p] = C
        for t in range(p + 1, q):
            out[t] = B
    return tuple(out)


def allowed(length):
    """Number of words of this length that obey the rule (state: ticks since the last letter other than A, mod 3)."""
    none, since = 1, [0, 0, 0]
    for _ in range(length):
        new = [0, 0, 0]
        new[0] = 2 * none                               # a first letter, B or C
        for k in range(3):
            d = (k + 1) % 3
            new[d] += since[k]                          # one more A
            if d:
                new[0] += since[k]                      # a letter of the forced type
        since = new
    return none + sum(since)


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 22
    words, total, bad, badpair = {(A,)}, 0, 0, 0
    for c in range(1, N + 1):
        new = set()
        for w in words:
            for bit in (0, 1):
                v = cell(w, bit)
                badpair += (v[:-1] != pairing_form(w, bit))
                new.add(v)
        words = new
        total += len(words)
        bad += sum(not obeys(w) for w in words)
    print(f"column words of all inputs, columns 1..{N}: {total} words ({len(words)} at column {N}), "
          f"rule violations {bad}, pairing-form mismatches {badpair}")

    random.seed(1)
    wrong = cols = 0
    for _ in range(300):
        n = random.randrange(8, 40)
        x = random.getrandbits(n) | (1 << (n - 1))
        w, prev = (A,), None
        for c in range(n + 60):
            if c > n:                                   # column c is above the input: the cell below it held 0
                ev = [(t, s) for t, s in enumerate(w) if s != A]
                k = (ev[0][1] - ev[0][0]) % 3 if ev else None
                if k is not None and prev is not None:
                    cols += 1
                    wrong += (k != (prev + 1) % 3)
                prev = k
            w = cell(w, (x >> c) & 1)
    print(f"kappa grows by 1 mod 3 per column above the input: {cols} column pairs on 300 random inputs, exceptions {wrong}")

    counts = [allowed(L) for L in range(1, 41)]
    print("words allowed by the rule, lengths 1..12:", counts[:12])
    print("growth at length 40: %.5f" % (counts[39] / counts[38]))


if __name__ == "__main__":
    main()
