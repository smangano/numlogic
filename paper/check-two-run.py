"""Integer checks for ranking-two-run.md. Run python3 -B paper/check-two-run.py."""
from fractions import Fraction
from math import lcm
from pathlib import Path
from runpy import run_path


# This helper uses integer rounding on an atanh series with a proved tail bound.
log_interval = run_path(str(Path(__file__).with_name("check-orbit-marker.py")))["log_interval"]

# Q, a, b, g, number of odd ticks in v, h, number of initial odd ticks
CASES = (
    (2, 4, 2, 2, 1, 2, 14),
    (3, 5, 5, 6, 3, 60, 226),
    (4, 5, 5, 12, 5, 444, 1554),
    (5, 6, 5, 360, 174, 17460, 60464),
    (6, 9, 6, 540, 264, 69960, 240336),
    (7, 8, 14, 1260, 624, 731383380, 2500618934),
)


def offset_word(g, b, p):
    """Recover v from its odd count, then check its full affine offset."""
    target = 2**(g+1) - 2**b - 1
    X = (-target * pow(3, -p, 2**g)) % 2**g
    chars = []
    offset = 0
    for j in range(g):
        if X % 2 == 0:  # X = x+1, so x is odd
            X = 3*X//2
            offset *= 3
            chars.append("1")
        else:
            X = (X+1)//2
            offset += 2**j
            chars.append("0")
    assert chars.count("1") == p and offset == target
    return "".join(chars)


def check_ratio(a, b, g, p, h, z):
    """Certify lo < 2^t A/K < hi without building the billion-bit powers."""
    t = z+g+b+h
    lo = 2**b+1-Fraction(1, 2**a)
    hi = 2**b+1-Fraction(1, 2**(a+1))
    if h < 100000:
        K = 3**(z+p) - 2**t
        A = 2**g-1 + 2**b*(2**(g+h)-1)
        assert K > 0 and lo*K < (A << t) < hi*K
        return

    # R = 3^(z+p) / 2^(t+g+h). With eps = 2^-50, the normalized
    # numerator lies in [2^b, 2^b + eps] and denominator in [R-eps,R].
    assert g > b and h >= 50
    eps = Fraction(1, 2**50)
    lower = (2**b+eps)/hi + eps
    upper = 2**b/lo
    assert Fraction(1, 2) < lower < upper < 1
    scale = 2**160

    def log(x):
        return log_interval(x.numerator, x.denominator, scale)

    ll, lh = log(Fraction(2))
    al, ah = log(Fraction(3, 2))
    # -log R = (t+g+h-z-p) log 2 - (z+p) log(3/2)
    i, j = t+g+h-z-p, z+p
    assert i > 0 and j > 0
    assert log(1/upper)[1] < i*ll-j*ah <= i*lh-j*al < log(1/lower)[0]


def direct_example(v):
    """Compute every tick of the first example and compare all bits."""
    K, A, z, L, k = 13300331, 63, 14, 6, 9154
    assert pow(2, k+L, K) == 1
    x = (2**z)*A*(2**(k+L)-1)//K-1
    y = x
    for tick in "1"*z+v+"0"*4:
        assert y % 2 == int(tick)
        y = (3*y+1)//2 if y % 2 else y//2
    assert y-x == A*2**k
    P = bin(x)[2:][::-1][:k-4]
    assert P.endswith("0")
    assert bin(x)[2:][::-1] == P + "1"*4 + "0"*2 + "1"
    assert bin(y)[2:][::-1] == P + "1"*6 + "0"*4 + "1"
    print(f"Direct orbit: {x.bit_length()} -> {y.bit_length()} bits in 20 ticks, "
          f"{len(P)} low bits unchanged")


if __name__ == "__main__":
    for Q, a, b, g, p, h, z in CASES:
        D = lcm(*range(1, Q+1))
        assert Q <= a <= 2*Q and Q <= b <= 2*Q
        assert g > 0 and h > 0 and g % D == h % D == 0
        v = offset_word(g, b, p)
        check_ratio(a, b, g, p, h, z)
        print(f"Q={Q}: offset, alignment and interval verified, t={z+g+b+h}")
        if Q == 2:
            direct_example(v)
