"""The defect-free ("half-frozen") form of the 13814 remainder system, checked against the integer map.

A remainder u at phase i is defect-free when, counting cells from the bottom, every cell at an even offset (odd phase)
or odd offset (even phase) is 1 up to the top.  The other ("free") cells carry z = 1 - bit.
Word form:  L_i  z_0 z_1 ... z_{J-1}  top     top = e (top cell is a frozen 1), o (top cell is a free 1), n (u = 0 at an odd phase)
  head rules   a0->1a   a1->1b   b0->0b   b1->0a           (a = scanner state A, b = B, on free cells)
  top rules    ae->1e   be->o    ao->e    bo->0e
  ticks        odd i:   L_i -> L_{i+1} b                    even i:  L_i z -> L_{i+1} (q_i + z)
  W locks      L_1 11->L_4   L_3 10->L_0   L_5 01->L_2   L_0 001->L_3   L_2 010->L_5   L_4 011->L_1
"""
import random, sys
sys.path.insert(0, "claude/review/checks")
from srs_13814 import F, Q, V, W, LONG
def encode(i, u):
    """Return (z list, top) or None if u is not defect-free at phase i."""
    if u == 0: return ([], 'n') if i % 2 else ([], 'e')
    bits = [(u >> j) & 1 for j in range(u.bit_length())]
    off = 0 if i % 2 else 1                       # offset of the first frozen cell
    z = []
    for j, b in enumerate(bits):
        frozen = (j % 2) == off
        if frozen:
            if b != 1: return None
        else: z.append(1 - b)
    top_frozen = ((len(bits) - 1) % 2) == off
    if top_frozen: return (z, 'e')
    assert z[-1] == 0
    return (z[:-1], 'o')
def decode(i, z, top):
    if top == 'n': return 0
    bits = []
    off = 0 if i % 2 else 1
    k = 0; j = 0
    while k < len(z):
        if (j % 2) == off: bits.append(1)
        else: bits.append(1 - z[k]); k += 1
        j += 1
    if top == 'e':
        if (j % 2) == off: bits.append(1)
        elif off == 1 and j == 0: pass            # even phase, no cells: u = 0
        else: raise ValueError
    else:
        if (j % 2) == off: bits.append(1); j += 1
        bits.append(1)
    return sum(b << t for t, b in enumerate(bits))
def tick(i, z, top):
    """One tick in word form (launch the head, run it to the top)."""
    j = (i + 1) % 6
    if i % 2:                                     # odd phase
        if top == 'n': return j, [], 'e'
        s = 1; rest = z
    else:
        if not z:
            if top == 'e': return (j, [], 'e') if Q[i] == 0 else (j, [], 'n')
            return (j, [], 'n') if Q[i] == 0 else (j, [], 'e')
        s = (Q[i] + z[0]) % 2; rest = z[1:]
    out = []
    for zz in rest:
        out.append(1 - s); s = (s + zz) % 2
    if top == 'e':
        if s == 0: out.append(1); top2 = 'e'
        else: top2 = 'o'
    else:
        if s == 0: top2 = 'e'
        else: out.append(0); top2 = 'e'
    return j, out, top2
LOCKS = {1: [1, 1], 3: [1, 0], 5: [0, 1], 0: [0, 0, 1], 2: [0, 1, 0], 4: [0, 1, 1]}
if __name__ == "__main__":
    random.seed(7); n = 0; nl = 0
    for _ in range(60000):
        i = random.randrange(6); J = random.randrange(0, 24)
        z = [random.randrange(2) for _ in range(J)]; top = random.choice('eo')
        if i % 2 == 0 and J == 0 and top == 'e': continue
        u = decode(i, z, top)
        assert encode(i, u) == (z, top), (i, z, top, u)
        j, z2, top2 = tick(i, z, top)
        u2 = F(u ^ Q[i])
        assert encode(j, u2) == (z2, top2), (i, z, top, u, u2, z2, top2)
        n += 1
        # locks: a W lock is available exactly when the word starts with the pattern (or the short forms at the top)
        pat = LOCKS[i]; avail = (u % 32 == W[i]); word_ok = z[:len(pat)] == pat
        short = (i, z, top) in ((0, [0, 0], 'e'), (4, [0, 1], 'e'), (2, [0, 1], 'o'))
        assert avail == (word_ok or short), (i, z, top, u)
        assert u % 32 != V[i]
        if short: assert u // 32 == 0
        if word_ok:
            assert encode((i + 3) % 6, u // 32) == (z[len(pat):], top), (i, z, top); nl += 1
    print(f"defect-free word form agrees with the integer map on {n} random ticks; {nl} W locks checked; no V lock is ever available")
