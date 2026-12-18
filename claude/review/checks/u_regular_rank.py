"""A candidate regular ranking for the five-state machine U
(Claude, bad-cop reply of 2026-12-16 on notes/five-state-progress.md).

U is re-implemented from the prose in the note, not imported from the repository.
The rank R(y) is a tuple compared lexicographically:

  y has only even wires lit :  (0, width of z, iota(z), 0)   z = y with odd wires deleted
  y has only odd  wires lit :  (0, width of z, iota(z), 1)   z = y/2 with odd wires deleted
  otherwise                 :  (1, p, 0, 0)                  p = least qualifying marker

iota(z) = 0 for even z, else the position of the lowest lit wire of z above wire 0
(0 if there is none).  The marker and guard are those of the note, Section 3.

Checked: R(U(y)) < R(y) for every 2 <= y < 2^21, for 200000 random seeds of up to
70 bits, and along three full orbits.  Also: on even-sparse words two ticks of U act
on z as the packed Gray map.          python3 -B claude/review/checks/u_regular_rank.py
"""
import random

EV = int('01'*400, 2)   # even wires
OD = EV << 1            # odd wires


def U(x):
    if x & 1 == 0:
        return x >> 1
    y, out, i, c = x >> 1, 0, 0, 2
    while y or c:
        b = y & 1
        out |= ((b + c) & 1) << i
        c = 2 if b else max(c-1, 0)
        y >>= 1
        i += 1
    return out


def marker(y):
    w = y.bit_length()
    g = [True]*(w+1)
    for p in range(1, w):
        g[p] = bool((y >> p) & 1) or ((not (y >> (p-1)) & 1) and g[max(p-2, 0)])
    for p in range(w):
        if g[p]:
            above = (OD if p % 2 == 0 else EV) >> (p+1) << (p+1)   # wires p+1, p+3, ...
            if y & above == 0:
                return p
    return None


def pack(y):
    z = i = 0
    while y:
        z |= (y & 1) << i
        y >>= 2
        i += 1
    return z


def zrank(z):
    if z & 1 == 0:
        return z.bit_length(), 0
    t = z >> 1
    return z.bit_length(), (t & -t).bit_length()


def R(y):
    if y & OD == 0:
        return (0,) + zrank(pack(y)) + (0,)
    if y & EV == 0:
        return (0,) + zrank(pack(y >> 1)) + (1,)
    p = marker(y)
    assert p is not None and p > 0
    return (1, p, 0, 0)


def gray(z):
    return z ^ (z >> 1) if z & 1 else z >> 1


def main():
    orbit, x = [31], 31
    for _ in range(20):
        x = U(x)
        orbit.append(x)
    assert orbit[:6] == [31, 47, 71, 171, 257, 642] and orbit[16:18] == [16, 8] and x == 1
    for x in range(2, 5000):
        assert U(x).bit_length() == x.bit_length() + (1 if x & 1 else -1)
    for z in range(1, 1 << 12):
        y = sum(((z >> i) & 1) << (2*i) for i in range(12))
        assert pack(U(U(y))) == gray(z) and U(U(y)) & OD == 0
    print("orbit of 31, width law and packed Gray map on sparse words: ok")
    N = 1 << 21
    assert all(R(U(y)) < R(y) for y in range(2, N))
    print("R(U(y)) < R(y) for all 2 <= y < 2^21")
    rng = random.Random(7)
    for _ in range(200000):
        y = rng.getrandbits(rng.randrange(20, 70)) | 1 << rng.randrange(1, 20)
        assert R(U(y)) < R(y)
    for s in (2**61-1, 3**40, rng.getrandbits(64) | 1):
        y, n = s, 0
        while y != 1:
            assert R(U(y)) < R(y)
            y, n = U(y), n+1
        print(f"seed of {s.bit_length()} bits: rank decreases at each of {n} ticks to 1")
    print("200000 random seeds up to 70 bits: ok")


if __name__ == "__main__":
    main()
