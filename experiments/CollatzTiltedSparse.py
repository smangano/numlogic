"""A finite certificate for infinite sparse families of the 7/13 return test.

Run python3 -B experiments/CollatzTiltedSparse.py to test at most three ones or at
most three zeros among the certified low bits of k. Higher bits are free.

For X(k) = (3^(8k+6)-1)/8, let tau(k) be the first positive j with
13*oddCount(X(k),j) <= 7*j. Changing k by a multiple of 2^i preserves
the first i+2 parities (CollatzTiltedFamily.seed_lift and affine lifting).
Thus a return at j certifies an entire residue class modulo 2^(j-2).

Explore set bits of a mask in increasing order. Its representative is
k = mask for sparse ones, or k = -1-mask for sparse zeros. Negative k
only names a residue class. Every power is evaluated modularly. At each
node the next set bit can matter only below tau(k)-2. All larger choices,
including any subsequent higher bits, already have the parent's return.
If J is the maximum over the tree, the first J-2 parameter bits suffice.
The actual bit-length deadline is checked separately at the small inputs.
"""

from argparse import ArgumentParser
from functools import lru_cache

from CollatzTiltedFamily import direct, first_return, seed_low


def block_entry(x, width):
    """Score change, smallest nonempty prefix score, and affine map."""
    score = odds = 0
    low = 6
    for _ in range(width):
        bit = x & 1
        odds += bit
        score += 13 * bit - 7
        low = min(low, score)
        x = (3 * x + 1) >> 1 if bit else x >> 1
    return score, low, 3**odds, x


WIDTH = 12
MASK = (1 << WIDTH) - 1
TABLE = [block_entry(x, WIDTH) for x in range(1 << WIDTH)]


def fast_return(x, width):
    """Skip only blocks in which every prefix stays strictly positive."""
    score = j = 0
    while j + WIDTH <= width:
        delta, low, scale, base = TABLE[x & MASK]
        if score + low <= 0:
            break
        score += delta
        x = scale * (x >> WIDTH) + base
        j += WIDTH
    for _ in range(min(width - j, WIDTH)):
        j += 1
        if x & 1:
            score += 6
            x = (3 * x + 1) >> 1
        else:
            score -= 7
            if score <= 0:
                return j
            x >>= 1
    return None


@lru_cache(maxsize=None)
def powers(width, zeros):
    """Factors for the bits in 3^(6+8*mask) or 3^(-2-8*mask)."""
    modulus = 1 << (width + 3)
    base = pow(3, -2 if zeros else 6, modulus)
    factor = pow(3, -8 if zeros else 8, modulus)
    factors = []
    for _ in range(width - 2):
        factors.append(factor)
        factor = factor * factor % modulus
    return base, factors, modulus - 1


def sparse_seed(bits, width, zeros):
    base, factors, mask = powers(width, zeros)
    for i in bits:
        if i >= width - 2:
            break
        base = (base * factors[i]) & mask
    return (base - 1) >> 3


def certify(weight, zeros, cap, audit_all=False):
    """Return the uniform bit cutoff and the exceptional small k."""
    family = "zeros" if zeros else "ones"
    counts = [0] * (weight + 1)
    peaks = [(0, ()) for _ in counts]
    audited = 0

    def check(bits, j):
        # Independent modular exponentiation and individual shortcut steps.
        # Use the ordinary positive representative even for the zero family.
        nonlocal audited
        mask = sum(1 << i for i in bits)
        k = (~mask if zeros else mask) % (1 << (j - 2))
        x = seed_low(k, j)
        rounded = 1 << (j - 1).bit_length()
        lifted = sparse_seed(bits, rounded, zeros) % (1 << j)
        if x != lifted or first_return(x, j) != j:
            raise ArithmeticError((family, bits, j, "direct replay differs"))
        audited += 1

    def visit(bits):
        depth = len(bits)
        start = bits[-1] + 1 if bits else 0
        # A visited child shares its parent's still-positive first start+1
        # steps. Its return must lie strictly beyond those shared steps.
        width = min(cap, max(128, 1 << (start + 1).bit_length()))
        while True:
            j = fast_return(sparse_seed(bits, width, zeros), width)
            if j is not None:
                break
            if width >= cap:
                raise ArithmeticError((family, bits, "no certificate through", cap))
            width = min(cap, 2 * width)
        if j < start + 2:
            raise ArithmeticError((family, bits, "premature return", j))
        counts[depth] += 1
        if audit_all or depth <= 2 or counts[depth] % 8192 == 0:
            check(bits, j)
        if j > peaks[depth][0]:
            peaks[depth] = j, bits
        if depth < weight:
            for i in range(start, j - 2):
                visit(bits + (i,))

    visit(())
    for depth, (j, bits) in enumerate(peaks):
        if j:
            check(bits, j)
        print(f"{family} depth={depth} nodes={counts[depth]} max_tau={j} bits={bits}")
    longest = max(j for j, _ in peaks)
    low = longest - 2
    low_mask = (1 << low) - 1
    # 3^2 > 2^3 implies bit_length(X(k)) >= 12*k + 7.
    cutoff = max(0, (longest - 7 + 11) // 12)
    misses = []
    for k in range(cutoff):
        relevant = (~k if zeros else k) & low_mask
        if relevant.bit_count() <= weight and direct(k) is None:
            misses.append(k)
    print(f"At most {weight} {family} in the low {low} bits gives tau <= {longest}.")
    print(f"Direct node replays={audited}, deadline cutoff={cutoff}, misses={misses}")
    return low, longest, misses


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--weight", type=int, default=3)
    parser.add_argument("--family", choices=("ones", "zeros", "both"), default="both")
    parser.add_argument("--cap", type=int, default=8192,
                        help="abort rather than certify a node surviving this many inputs")
    parser.add_argument("--audit-all", action="store_true",
                        help="also replay every leaf by individual steps and direct powers")
    args = parser.parse_args()
    if args.weight < 0 or args.cap < 4:
        parser.error("require --weight >= 0 and --cap >= 4")
    for zeros in (False, True):
        if args.family == "both" or args.family == ("zeros" if zeros else "ones"):
            certify(args.weight, zeros, args.cap, args.audit_all)
