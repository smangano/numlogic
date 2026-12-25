"""Copy-flip tables 1494, 14031, 18015: exhaustive search with merging, by columns.

    python3 -B claude/review/checks/merged-search/merged.py N [CODE]      CODE is 1494 (default), 14031 or 18015

A column is a fixed piece of the row followed through the ticks (column = position + tick, because every tick drops
the low bit).  The word u_s lists the scanner states that enter column s at ticks 0..s.  u_0 is the start state alone,
and u_{s+1} = D_b(u_s) + start state, where b is input bit s and D_b runs the one-bit cell of column s through those
states.  Everything that happens in columns >= n is a function of u_n.  So two inputs of n bits with the same word have
the same rows from tick n on, and the same widths above n before that: they form one class.

For each n the script lists the classes of the inputs of exactly n bits, with the number of inputs in each.  From each
class it rebuilds the row at tick n and the widths before it, then follows that row until its width first drops below n
(every narrower input was treated at a smaller n) or it closes a cycle.  It prints the largest excursion H above the
starting width and the number of inputs by excursion height.  If the run reaches N without stopping, every input below
2^N ends in a cycle.  `excursion.c` produces the same table by brute force.
"""
import sys
import time

NEXT = ((0, 1), (2, 0), (0, 0))     # NEXT[state][bit]; states A, B, C = 0, 1, 2
OUT = ((0, 1), (1, 0), (1, 0))      # OUT[state][bit]
START = {1494: 0, 14031: 1, 18015: 2}

TAB = [[None] * 256 for _ in range(3)]
for _q in range(3):
    for _byte in range(256):
        _s, _o = _q, 0
        for _i in range(8):
            _bit = (_byte >> _i) & 1
            _o |= OUT[_s][_bit] << _i
            _s = NEXT[_s][_bit]
        TAB[_q][_byte] = (_o, _s)


def tick(x, q0=0):
    """One tick on an integer: scan from the low bit starting in state q0, then drop the low output bit."""
    q, y, i = q0, 0, 0
    while x or q:
        o, q = TAB[q][x & 255]
        y |= o << i
        x >>= 8
        i += 8
    return y >> 1


def step(u, b, q0=0):
    """The word of the next column: D_b(u) followed by the start state."""
    out = bytearray(len(u) + 1)
    for i, q in enumerate(u):
        out[i] = NEXT[q][b]
        b = OUT[q][b]
    out[len(u)] = q0
    return bytes(out)


def rebuild(u, n):
    """From the word of an n-bit input: the row at tick n, and for each tick t < n the highest column >= n that holds
    a 1 at tick t (n - 1 if there is none)."""
    w = bytearray(u[:n])            # the states at ticks 0..n-1; later ticks see these columns from tick n on
    top = [n - 1] * n
    z, s = 0, n
    while any(w):
        b = 0
        for t in range(n):
            if b:
                top[t] = s
            q = w[t]
            w[t] = NEXT[q][b]
            b = OUT[q][b]
        if b:
            z |= 1 << (s - n)
        s += 1
    return z, top


def fate(u, n, q0=0):
    """(largest width before the width first drops below n or a cycle closes, ticks used)."""
    z, top = rebuild(u, n)
    best = n
    for t in range(1, n):
        width = top[t] - t + 1
        if width < n:
            return best, t
        best = max(best, width)
    t, saved, power, lam = n, z, 1, 0
    while True:
        width = z.bit_length()
        if width < n:
            return best, t
        best = max(best, width)
        z = tick(z, q0)
        t += 1
        if z == saved:
            return best, t
        lam += 1
        if lam == power:
            saved, power, lam = z, power * 2, 0


def classes(n, q0=0):
    """Words of the inputs of exactly n bits, with the number of inputs in each."""
    U = {bytes([q0]): 1}
    for _ in range(n - 1):
        nxt = {}
        for u, c in U.items():
            for b in (0, 1):
                v = step(u, b, q0)
                nxt[v] = nxt.get(v, 0) + c
        U = nxt
    W = {}
    for u, c in U.items():
        v = step(u, 1, q0)
        W[v] = W.get(v, 0) + c
    return W


if __name__ == "__main__":
    N = int(sys.argv[1])
    code = int(sys.argv[2]) if len(sys.argv) > 2 else 1494
    q0 = START[code]
    U = {bytes([q0]): 1}            # words of all prefixes of n - 1 bits
    t0 = time.time()
    for n in range(1, N + 1):
        W = {}
        for u, c in U.items():
            v = step(u, 1, q0)
            W[v] = W.get(v, 0) + c
        counts, longest = {}, 0
        for v, c in W.items():
            best, t = fate(v, n, q0)
            counts[best - n] = counts.get(best - n, 0) + c
            longest = max(longest, t)
        assert sum(counts.values()) == 1 << (n - 1)
        H = max(counts)
        print(f"{code} n={n:2d}  H={H:2d}  classes={len(W):8d} of {1 << (n - 1)} inputs  counts by height: "
              + " ".join(str(counts.get(h, 0)) for h in range(H + 1)) + f"   [{time.time() - t0:.0f} s]", flush=True)
        for u, c in U.items():
            v = step(u, 0, q0)
            W[v] = W.get(v, 0) + c
        U = W
