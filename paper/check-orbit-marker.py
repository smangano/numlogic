"""Check a small orbit and certify the first hit of a specific ratio interval.

Run python3 -B paper/check-orbit-marker.py. Only s,e divisible by the
full modulus are considered. The Lean proof supplies arbitrarily large
seeds without needing their binary expansions. The minimality checks
are separate integer computations, not part of the Lean proof.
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
    ll, lh = log_interval(4*N, 4*H+3, scale)
    ul, uh = log_interval(4*N, 4*H+1, scale)
    assert D > len(high)+3
    # Put s = D*u and e = D*v. Search the triangle 0 < u,v, u+v < q.
    # For j = u*p - v*q, the absolute difference between 2*D*bl*j
    # and q*scale*ln(3^s / 2^(s+2e)) is bounded by error below.
    # No approximation theorem about the chosen p/q is needed.
    p, q = convergent(al, 2*bl, 100*N*D)
    error = D*q*(max(abs(q*al-2*p*bl), abs(q*ah-2*p*bl)) + 2*q*(bh-bl))
    first = (q*ll-error) // (2*D*bl)
    last = (q*uh+error) // (2*D*bl)
    inv = pow(p, -1, q)
    hits = []
    for j in range(first, last+1):
        # Each j has at most one solution in the triangle since u < q.
        u = (j*inv) % q
        v = (u*p-j) // q
        if u <= 0 or v <= 0 or u+v >= q:
            continue
        s, e = D*u, D*v
        lo, hi = s*al - 2*e*bh, s*ah - 2*e*bl
        if hi <= ll or lo >= uh:
            continue
        if not (lh < lo <= hi < ul):
            raise ArithmeticError("ambiguous interval, increase the precision")
        hits.append((s+e, s, e))
    # One hit below D*q proves the excluded times cannot improve the minimum.
    if not hits:
        raise ArithmeticError("no hit in the finite search, increase the denominator threshold")
    ticks, s, e = min(hits)
    assert ticks < D*q and e > len(high)+3
    assert s % D == e % D == e % (n+1) == 0
    print(f"n={n}, states={states}, high ones={a}, header bits={len(high)}")
    print(f"residues checked={last-first+1}, hits below D*q={len(hits)}")
    print(f"s={s}\ne={e}\nminimum ticks in this interval={ticks}")
    return ticks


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
