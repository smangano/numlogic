"""Check a small orbit and find finite certificates for aligned run lengths.

Run python3 -B paper/check-orbit-marker.py. Uses only integers. The search
selects the run lengths. The Lean proof gives existence of the much larger
seeds without needing their entire binary expansions.
"""
from math import lcm


def log_interval(n, d, scale):
    """Integer bounds for scale * ln(n/d) by the atanh series, 1 < n/d <= 2."""
    assert d < n <= 2*d
    a, b = n-d, n+d
    num, den = 2*scale*a, b
    lower, count = 0, 0
    while True:
        term = num // (den*(2*count+1))
        if term == 0:
            # The omitted tail is < 1/(1 - (a/b)^2) <= 9/8.
            # Each earlier floor lost less than one unit.
            return lower, lower + count + 2
        lower += term
        count += 1
        num *= a*a
        den *= b*b


def convergent(x, y, threshold):
    p0, p, q0, q = 0, 1, 1, 0
    while y:
        a, r = divmod(x, y)
        p0, p = p, a*p + p0
        q0, q = q, a*q + q0
        if q >= threshold:
            return p, q
        x, y = y, r
    raise ArithmeticError("increase the precision")


def check(n):
    a, states = n*(n+1), 9*n+22
    high = "1"*a + ("0" + "1"*n)*n + "00"  # ordinary high-first writing
    H, N = int(high, 2), 1 << len(high)
    D = lcm(*range(1, states+1))
    scale = 1 << (4*(len(high)+D.bit_length()+32))
    al, ah = log_interval(3, 2, scale)
    bl, bh = log_interval(2, 1, scale)
    _, lower = log_interval(4*N, 4*H+3, scale)
    upper, _ = log_interval(4*N, 4*H+1, scale)
    # The convergent only suggests a candidate. The inequalities below
    # independently certify it with outward-rounded integer bounds.
    p, q = convergent(al, 2*bl, 100*N*D)
    j = q*(lower+upper) // (4*D*bl)
    u = (j*pow(p, -1, q)) % q
    v = (u*p-j) // q
    s, e = D*u, D*v
    assert s > 0 and e > len(high)+3
    assert s % D == e % D == e % (n+1) == 0
    assert lower < s*al - 2*e*bh <= s*ah - 2*e*bl < upper
    print(f"n={n}, states={states}, high ones={a}, header bits={len(high)}")
    print(f"s={s}\ne={e}\nticks={s+e}")


def small_orbit():
    x = 684783
    path = [x]
    for _ in range(5):
        y = path[-1]
        path.append((3*y+1)//2 if y % 2 else y//2)
    assert path == [684783, 1027175, 1540763, 2311145, 3466718, 1733359]
    assert f"{path[-1]:b}" == "1" + f"{x:b}"
    print("Small extension:", " -> ".join(map(str, path)))


if __name__ == "__main__":
    small_orbit()
    check(2)
    check(22)
