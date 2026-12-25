"""Finite checks of the exact identities in notes/1494-structure.md.  Standard library only, about 5 s.

Bits are numbered from the low end.  S is the scan of table 1494 without the drop, F(x) = S(x) >> 1 the tick.
Integers double as polynomials over GF(2): bit i is the coefficient of X^i.
"""
from scan import S, F, Sinv


def clmul(a, b):
    """Product of two GF(2) polynomials."""
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def resets(y):
    """R(y): the positions holding the 3rd, 6th, ... one of a run of ones of y."""
    r = run = i = 0
    while y >> i:
        if (y >> i) & 1:
            run += 1
            if run % 3 == 0:
                r |= 1 << i
        else:
            run = 0
        i += 1
    return r


def gf4(poly):
    """Value of a GF(2) polynomial at w, a root of X^2 + X + 1, as a pair (c0, c1) meaning c0 + c1*w."""
    c = [0, 0, 0]
    i = 0
    while poly >> i:
        if (poly >> i) & 1:
            c[i % 3] ^= 1
        i += 1
    # w^2 = w + 1
    return (c[0] ^ c[2], c[1] ^ c[2])


def main():
    # 1. The scan is a bijection and the inverse scan is (1+X) Y + X R(Y).
    for x in range(1 << 16):
        y = S(x)
        assert Sinv(y) == x
        assert Sinv(x) == x ^ (x << 1) ^ (resets(x) << 1)
        assert S(Sinv(x)) == x
    print("1. inverse scan = (1+X) Y + X R(Y), all Y below 2^16")

    # 2. F(2x) = S(x), F(2m+1) = b(m), S(2^j (2m+1)) = 2^j (2 b(m) + 1), b = the scan started in state B.
    for m in range(1 << 12):
        assert F(2 * m) == S(m)
        assert F(2 * m + 1) == S(m, 1)
        for j in range(5):
            assert S((2 * m + 1) << j) == (2 * S(m, 1) + 1) << j
    print("2. F(2x) = S(x), F(2m+1) = b(m), the scan fixes the lowest one")

    # 3. Row recurrence f_t = U f_(t+1) + (1+X) o_t + X rho_t with U = X + X^2, and the charge at w.
    U = 0b110
    for x in list(range(1, 3000)) + [4496667, 0x1d3cbdf3575]:
        f = x
        for _ in range(40):
            y = S(f)
            g = y >> 1
            o = f & 1
            rho = resets(y)
            assert f == clmul(U, g) ^ (0b11 * o) ^ (rho << 1)
            # at w: U = 1, 1 + w = w^2, so f(w) = g(w) + w^2 o + w rho(w)
            a0, a1 = gf4(f)
            b0, b1 = gf4(g)
            r0, r1 = gf4(rho << 1)
            assert (a0, a1) == (b0 ^ o ^ r0, b1 ^ o ^ r1)
            # at X = 1: the number of ones of a row has the parity of the number of resets of its tick
            assert bin(f).count("1") % 2 == bin(rho).count("1") % 2
            f = g
    print("3. f_t = U f_(t+1) + (1+X) o_t + X rho_t, its value at w and at X = 1")

    # 4. Cycle equation (1 + U^p) f_0 = sum_k U^k ((1+X) o_k + X rho_k) on known cycles.
    for x in (11, 22, 155, 0x1d3cbdf3575, 0x2c51ad79ef1bf331b4d6ca2f8b):
        rows = [x]
        while True:
            z = F(rows[-1])
            if z == x:
                break
            rows.append(z)
        p = len(rows)
        Up = 1
        rhs = 0
        for f in rows:
            d = (0b11 * (f & 1)) ^ (resets(S(f)) << 1)
            rhs ^= clmul(Up, d)
            Up = clmul(Up, U)
        assert clmul(Up ^ 1, x) == rhs
        assert p % 3 == 0
    print("4. cycle equation on cycles of period 3, 18 and 12")

    # 5. One-way automaton: cell t holds (bit j of row t, state of scanner t after column j).
    #    B' = B[t+1] xor [R != A],  R' = B[t+1] * (R + 1) mod 3, from the parity bits alone.
    for x in list(range(1, 600)) + [4496667]:
        T = 60
        rows = [x]
        for _ in range(T + 70):
            rows.append(F(rows[-1]))
        B = [r & 1 for r in rows]
        R = [1 if r & 1 else 0 for r in rows]
        for j in range(1, 60):
            n = len(B) - 1
            B, R = ([B[t + 1] ^ (1 if R[t] else 0) for t in range(n)],
                    [(B[t + 1] * (R[t] + 1)) % 3 for t in range(n)])
            for t in range(T):
                assert B[t] == (rows[t] >> j) & 1
    print("5. the one-way automaton rebuilds every row from the parity bits")

    # 6. The glider and its neutral mode.
    y = 57
    for _ in range(4):
        y = S(y)
    assert y == 1 + 32 * 57
    assert [F(11), F(28), F(58)] == [28, 58, 11] and [F(22), F(57), F(119)] == [57, 119, 22]
    widths = []
    z = 57 << 40          # the glider far above a low end that sends up state A
    for _ in range(5):
        widths.append(z.bit_length())
        z = S(z)
    assert [b - a for a, b in zip(widths, widths[1:])] == [2, 2, -1, 2]
    print("6. S^4(57) = 1 + 32*57 (moves +2 +2 -1 +2 per scan), and the two three-cycles")

    # 7. Growth probabilities of the first two ticks on all inputs of one width: 4/7 and 13/21.
    n = 16
    cnt = [0, 0]
    for x in range(1 << (n - 1), 1 << n):
        y = x
        for t in range(2):
            w = y.bit_length()
            y = F(y)
            cnt[t] += y.bit_length() == w + 1
    tot = 1 << (n - 1)
    assert abs(cnt[0] / tot - 4 / 7) < 1e-3 and abs(cnt[1] / tot - 13 / 21) < 1e-3
    print("7. first two growth probabilities at width 16: %.5f %.5f (4/7 = %.5f, 13/21 = %.5f)"
          % (cnt[0] / tot, cnt[1] / tot, 4 / 7, 13 / 21))

    # 8. Section 1(d): F^t(x) = g_t(0^inf) with g_{t+1} = (a g_t)|_0 once t is at least the width.
    #    A product of states is a list, applied left to right.  Feeding one letter through the list
    #    gives the output letter and the section.
    def feed(states, bit):
        out = []
        for st in states:
            bit ^= 1 if st else 0            # the state writes x xor [state != A]
            out.append((st + 1) % 3 if bit else 0)
        return bit, out
    for x in range(1, 1 << 10):
        g = []
        y = x
        for t in range(x.bit_length() + 12):
            _, g = feed(g + [0], (x >> t) & 1)      # g_{t+1} = (a g_t) at the next letter of x
            y = F(y)
            if t + 1 >= x.bit_length():
                value, h = 0, g
                for i in range(y.bit_length() + 3):  # read g_{t+1}(0^inf) bit by bit
                    bit, h = feed(h, 0)
                    value |= bit << i
                assert value == y, (x, t)
    print("8. F^t(x) = g_t(0^inf) with g_{t+1} = (a g_t)|_0, for x < 1024 and 12 ticks past the width")
    print("all checks passed")


if __name__ == "__main__":
    main()
