"""Reproduce the finite checks for paper/prefix-control.md with Python 3.9+."""

from random import Random


def T(x):
    return (3*x+1)//2 if x & 1 else x//2


def G(x):
    return (x ^ (x >> 1)) if x & 1 else x >> 1


def run(step, x, k):
    for _ in range(k):
        x = step(x)
    return x


def bounds(h):
    """Return t and m from the lower and upper bounds and the slope period."""
    H = 1 << h
    t = m = 0
    while 3**(t+1) < H:
        t += 1
    while 3**m < 2*H:
        m += 1
    return t, m, H//4


def program(h, exponent, b):
    """Construct a single low word for z -> 3^exponent z + b (mod 2^h)."""
    assert h >= 3 and 0 <= b < 1 << h
    _, m, period = bounds(h)
    r = (exponent-m) % period
    H = 1 << h
    B = 1 + ((b+1)*pow(3, -r, H)-1) % H
    if ((B << r)-1) % 3 == 0:
        B += H
    p, k = (B << r)-1, r
    for _ in range(m):
        # Reverse an odd step followed by j-1 even steps.
        j = next(j for j in range(1, 5) if (p << j) % 9 in (4, 7))
        p = ((p << j)-1)//3
        k += j
    assert 0 <= p < 1 << k
    K = 4*m+period-1
    return p << (K-k), K


def gray_multiplier(s):
    """Binary coefficients of (1+X)^s over F2."""
    v = 1
    for _ in range(s):
        v ^= v << 1
    return v


def least_common_length(step, h, cutoff):
    """Exact reachability using pairs (number of odd steps, entire offset).

    Begin with an empty prefix. Appending bit u above it adds 3^s*u
    (XORs (1+X)^s*u for G) before taking the next tick. No truncation
    of the offset is allowed when computing the next level.
    """
    H = 1 << h
    order = H//4 if step is T else 1 << (h-1).bit_length()
    multiplier = [3**s if step is T else gray_multiplier(s) for s in range(cutoff+1)]
    states = {(0, 0)}
    for k in range(cutoff+1):
        actual = {(s % order, a % H) for s, a in states}
        if len(actual) == order*H:
            return k
        if k == cutoff:
            break
        new = set()
        for s, a in states:
            for y in (a, a+multiplier[s] if step is T else a ^ multiplier[s]):
                new.add((s+(y & 1), step(y)))
        states = new
    raise ValueError("increase cutoff")


def signatures(step, h, k):
    """Direct truth tables, independent of the two symbolic constructions."""
    H = 1 << h
    return {bytes(run(step, p+(z << k), k) % H for z in range(H))
            for p in range(1 << k)}


def delayed(d):
    """Check the full response count, varying z over d+1 bits."""
    M = 1 << (d+1)
    f = bytes(run(T, n, d) & 1 for n in range(M))
    words = set()
    for t in range(M//4):
        a = pow(3, t, M)
        for b in range(M):
            words.add(bytes(f[(a*x+b) % M] for x in range(M)))
    return len(words)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the checks execute.")
    # The four program wires, read low first, are 1,1,1,0.
    example = [run(T, 7 + (z << 4), 4) for z in range(8)]
    assert example == [13+27*z for z in range(8)]
    print("Low four bits 0111, outputs mod 8:", [x % 8 for x in example])
    print("h    T bounds    T minimum    G minimum")
    for h in range(3, 6):
        t, m, period = bounds(h)
        lo, hi = period+t, period+4*m-1
        t_min = least_common_length(T, h, 21)
        g_min = least_common_length(G, h, 21)
        assert lo <= t_min <= hi
        print(f"{h}   {lo:3}..{hi:2}       {t_min:2}           {g_min:2}")
        if h == 3:
            for step, k, size in [(T, t_min, 16), (G, g_min, 32)]:
                assert len(signatures(step, h, k-1)) < size
                assert len(signatures(step, h, k)) == size
    print("Checking every exponent class, offset and datum at these widths")
    for h in range(3, 8):
        H = 1 << h
        for t in range(H//4):
            for b in range(H):
                p, k = program(h, t, b)
                for z in range(H):
                    assert run(T, p+(z << k), k) % H == (pow(3,t,H)*z+b) % H
        print(f"h={h}: {H**3//4:,} checks")
    rng = Random(20261216)
    for h in (8, 9, 10, 11, 12):
        H = 1 << h
        for _ in range(100):
            t, b, z = (rng.randrange(H) for _ in range(3))
            p, k = program(h, t, b)
            assert run(T, p+(z << k), k) % H == (pow(3,t,H)*z+b) % H
    print("500 further sampled checks, h=8..12")
    for d in range(2, 8):
        size = delayed(d)
        assert size == 4**d
        print(f"d={d}: {size:,} different parity truth tables")


if __name__ == "__main__":
    main()
