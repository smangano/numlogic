"""Finite recoding checks, low bits first. Run python3 -B CollatzRecodingChecks.py."""


def step(x, a=3, c=1):
    return (a*x+c)//2 if x & 1 else x//2


def parity_table(n, a):
    """Q_a on n bits, built one width at a time from Q_a(T_a(x))."""
    q = [0]
    for j in range(n):
        mask = (1 << j) - 1
        q = [(x & 1) + 2*q[step(x, a) & mask] for x in range(2 << j)]
    assert len(set(q)) == 1 << n
    return q


def inverse(q):
    inv = [0]*len(q)
    for x, y in enumerate(q):
        inv[y] = x
    return inv


def check(table, a, c, flip, k, witnesses):
    mask = len(table)-1
    for x, y in enumerate(table):
        # Each successive width lifts both children to opposite children.
        if x:
            bit = 1 << (x.bit_length()-1)
            assert (y ^ table[x-bit]) & (2*bit-1) == bit
        assert (x ^ y) & 1 == flip
        # One tick consumes one bit of precision.
        assert (table[step(x) & mask] ^ step(y, a, c)) & (mask >> 1) == 0
    rows = [tuple(y >> k for y in table[p::1 << k]) for p in range(1 << k)]
    return len({rows[p] for p in witnesses}), len(set(rows))


def example():
    """The four 4-bit prefixes in the note and two 6-bit continuations."""
    q = parity_table(10, 3)
    inv5 = inverse(parity_table(10, 5))
    print("prefix   word   endpoint   section(0)   section(1)")
    for p in range(16):
        if not all((q[p] >> i) & 3 in (1, 2) for i in (0, 2)):
            continue
        x = p
        word = ""
        for _ in range(4):
            word += "O" if x & 1 else "E"
            x = step(x)
        print(f"{p:6}   {word}   {x:8}   {inv5[q[p]] >> 4:10}   {inv5[q[p+16]] >> 4:10}")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the checks execute.")
    example()
    print("Distinct residual tables on EO/OE witnesses / on all prefixes")
    print("m  k  h", *(f"{name:>10}" for name in
          ("3->5", "3->5 flip", "id", "negation", "shift", "3->3 flip")))
    for m in range(1, 5):
        k, h = 2*m, 2*m+2
        n = k+h
        mask = (1 << n)-1
        q = parity_table(n, 3)
        inv5 = inverse(parity_table(n, 5))
        witnesses = [p for p in range(1 << k)
                     if all(((q[p] >> i) & 3) in (1, 2) for i in range(0, k, 2))]
        assert len(witnesses) == 1 << m

        def counts(table, a, c=1, flip=False):
            return check(table, a, c, flip, k, witnesses)

        keep = counts([inv5[w] for w in q], 5)
        swap = counts([inv5[w ^ mask] for w in q], 5, flip=True)
        identity = counts(range(mask+1), 3)
        negation = counts([(-x) & mask for x in range(mask+1)], 3, -1)
        shift = counts(q, 1, -1)
        inv3 = inverse(q)
        auto = counts([inv3[w ^ mask] for w in q], 3, flip=True)
        assert keep[0] == swap[0] == shift[0] == auto[0] == 1 << m
        assert identity == (1, 1) and negation == (1, 2)
        results = keep, swap, identity, negation, shift, auto
        print(m, f"{k:2} {h:2}", *(f"{u}/{v}".rjust(10) for u, v in results))


if __name__ == "__main__":
    main()
