"""The five machines of the circuit-certificate note, as maps on integers.

T   shortcut Collatz
G   packed Gray map (polynomial Collatz over F_2)
U   the alternative five-state machine
H2  U slowed by a one-bit phase counter (H_d of notes/induction-cutoff.md, d = 2)
CF  copy-flip, table 1494
"""

def T(x):
    return x >> 1 if x & 1 == 0 else (3 * x + 1) >> 1

def G(p):
    return p >> 1 if p & 1 == 0 else p ^ (p >> 1)

def U(x):
    if x & 1 == 0:
        return x >> 1
    return (x >> 1) ^ ((x & ~(x >> 1)) << 1)

def slowed(d):
    def H(x):
        p, i = divmod(x, d)
        return x + 1 if i < d - 1 else d * U(p)
    return H

H2 = slowed(2)
H4 = slowed(4)

def CF(x):
    n = x.bit_length()
    p_prev, p_cur = 0, 0          # p_{i-1}, p_i  at i = 0
    x_prev = 0
    y = 0
    for i in range(n + 2):
        xi = (x >> i) & 1
        nxt = (xi & (1 - p_cur)) | ((1 - xi) & x_prev & (1 - p_prev)) if i >= 1 else xi
        # nxt = p_{i+1};  y_i = x_{i+1} xor p_{i+1}
        y |= (((x >> (i + 1)) & 1) ^ nxt) << i
        p_prev, p_cur, x_prev = p_cur, nxt, xi
    return y

MACHINES = {"T": T, "G": G, "U": U, "H2": H2, "H4": H4, "CF": CF}

def spread(p):
    d, i = 0, 0
    while p:
        d |= (p & 1) << (2 * i); p >>= 1; i += 1
    return d

def selftest():
    assert [T(x) for x in (1, 2, 3, 7)] == [2, 1, 5, 11]
    assert U(1) == 2 and U(2) == 1
    for p in range(1, 4096):
        assert U(U(spread(p))) == spread(G(p))
    # U against the carry description
    def U_scan(x):
        if x % 2 == 0: return x // 2
        q, out, i, r = 2, 0, 0, x >> 1
        for i in range(x.bit_length() + 3):
            b = (r >> i) & 1
            out |= ((q + b) & 1) << i
            q = 2 if b else max(q - 1, 0)
        return out
    for x in range(1, 4096):
        assert U(x) == U_scan(x), x
    assert [CF(11), CF(28), CF(58)] == [28, 58, 11]
    assert CF(22) != 22 and CF(CF(CF(22))) == 22 and CF(CF(CF(155))) != 155
    y = 155
    for _ in range(18): y = CF(y)
    assert y == 155
    assert H2(2 * 5 + 0) == 11 and H2(11) == 2 * U(5)
    return True

if __name__ == "__main__":
    print("selftest", selftest())
