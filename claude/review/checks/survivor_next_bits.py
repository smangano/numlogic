"""A falsifiable statistic for the middle rung of notes/ranking-entropy.md, section 5.

Sample n-tick numerical survivors at widths far beyond enumeration and ask
whether the bits that decide the NEXT ticks are uniform.  If they are, the
heuristic rate for surviving s further ticks is that of a fair walk; if the
low bits of T^n x were biased on this thin set, the heuristic and any
conjectured exponent would have to change.

Sampling: a uniform word of length n with ceil(n/log2 3) ones is rotated to
start just after a minimum of the walk (lambda*odd count - ticks), which makes
every prefix nonnegative.  The parity bijection turns the word into the unique
x < 2^n with that parity word; ballot words give T^i x >= x for all i <= n.
We keep x with exactly n bits.  These are the dominant part of the survivors,
not all of them.  Both signs are run.  Imports nothing from the repository.
"""
import random, sys
from math import log2, ceil

LAM = log2(3)

def ballot_word(n, rng):
    k = ceil(n / LAM)
    w = [1] * k + [0] * (n - k)
    rng.shuffle(w)
    best, pos, s = 0.0, 0, 0.0
    for i, b in enumerate(w):
        s += LAM * b - 1
        if s < best:
            best, pos = s, i + 1
    return w[pos:] + w[:pos]

def seed_from_word(w, sign):
    """Return (x, T^n x, 3^p) for the x < 2^n whose first n parities are w."""
    x, a, m, t = 0, 0, 1, 0          # T^t(x + 2^t h) = a + m h
    for b in w:
        if (a & 1) != b:
            x |= 1 << t
            a += m
        if b:
            a = (3 * a + sign) // 2
            m *= 3
        else:
            a //= 2
        t += 1
    return x, a

def run(n, samples, sign, rng, j=8, ahead=64):
    cells = [0] * (1 << j)
    odd = [0] * ahead
    kept = alive = 0
    while kept < samples:
        x, y = seed_from_word(ballot_word(n, rng), sign)
        if x.bit_length() != n:
            continue
        kept += 1
        cells[y & ((1 << j) - 1)] += 1
        z, ok = y, True
        for i in range(ahead):
            odd[i] += z & 1
            z = (3 * z + sign) // 2 if z & 1 else z // 2
            if z < x:
                ok = False
        alive += ok
    exp = samples / (1 << j)
    chi = sum((c - exp) ** 2 / exp for c in cells)
    dof = (1 << j) - 1
    zscore = (chi - dof) / (2 * dof) ** 0.5
    frac = sum(odd) / (samples * ahead)
    zodd = (frac - 0.5) * 2 * (samples * ahead) ** 0.5
    print("sign %+d n=%4d samples=%d  chi2(low %d bits)=%.1f on %d dof (z=%+.2f)  "
          "odd fraction next %d ticks=%.4f (z=%+.2f)  alive after %d more=%.4f"
          % (sign, n, samples, j, chi, dof, zscore, ahead, frac, zodd, ahead, alive / samples))

if __name__ == "__main__":
    rng = random.Random(20261217)
    for sign in (1, -1):
        for n in (200, 800):
            run(n, 20000, sign, rng)
