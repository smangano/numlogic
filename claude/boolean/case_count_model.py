"""Size of the case analysis in cover.c, in a model that forgets the state.

cover.c fixes the low j wires of an input of width B. After j ticks the class
holds  a + 3^s * y  with  0 <= a < 3^s,  where s counts the true low-wire
readings. The class is open while its largest member is at least 2^(B-1):

    a + 3^s * (2^(B-j) - 1) >= 2^(B-1).

Since a < 3^s, an open class has  3^s > 2^(j-1).  The model keeps only that
necessary condition, which depends on j and s alone:

    O(j) = number of reading words of length j such that every prefix of
           length i >= 1 with t true readings has 3^t > 2^(i-1).

In the other direction, a >= 0 shows that a class with 3^s >= 2^j is open at
every depth j <= B-1. Let L(j) count the reading words of length j all of
whose prefixes of length i >= 1 have 3^t >= 2^i.

Every reading word of length j belongs to exactly one choice of the low j
wires, so for every width B

    L(B-1)  <=  singles(B)  <=  O(B-1),
    1 + L(0) + ... + L(B-2)  <=  certificates(B)  <=  1 + O(0) + ... + O(B-2).

(The second line holds because the cases form a binary tree whose inner nodes
are the open classes at depths 0 .. B-2.)

The script prints both bounds next to the output of cover.c when a file with
that output is given, and then how the counts grow:  log2 O(j) - h*j +
1.5*log2 j  settles to a constant, where h = 0.94996 is the binary entropy of
log 2 / log 3, and the same holds for L(j). So both counts are
c * 2^(h j) * j^(-3/2), with different constants c.

Run:  python3 case_count_model.py [DEPTH] [COVER_OUTPUT]
      python3 case_count_model.py 4000 cover_28.txt
"""
import math
import sys


def open_counts(depth, lower=False):
    """O(0..depth), or L(0..depth) when lower is set; exact integers."""
    counts = [1]
    row = {0: 1}                       # true readings so far -> number of words
    pow3 = [1]
    for j in range(1, depth + 1):
        nxt = {}
        for s, c in row.items():
            for t in (s, s + 1):
                while len(pow3) <= t:
                    pow3.append(pow3[-1] * 3)
                if lower:
                    keep = pow3[t] >= (1 << j)      # 3^t >= 2^j
                else:
                    keep = 2 * pow3[t] > (1 << j)   # 3^t > 2^(j-1)
                if keep:
                    nxt[t] = nxt.get(t, 0) + c
        row = nxt
        counts.append(sum(row.values()))
    return counts


def log2_int(n):
    bits = n.bit_length()
    if bits <= 1000:
        return math.log2(n)
    shift = bits - 1000
    return math.log2(n >> shift) + shift


def main():
    depth = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
    cover_file = sys.argv[2] if len(sys.argv) > 2 else None
    theta = math.log(2) / math.log(3)
    h = -(theta * math.log2(theta) + (1 - theta) * math.log2(1 - theta))
    O = open_counts(depth)
    L = open_counts(depth, lower=True)
    print(f"theta = {theta:.6f}   h = {h:.6f}")

    if cover_file:
        print("\nB   L(B-1)  singles(cover)  O(B-1)   lower bound  certificates(cover)  upper bound  ratio to upper")
        upper, lower = [0], [0]                    # upper[k] = O(0)+...+O(k-1)
        for c in O:
            upper.append(upper[-1] + c)
        for c in L:
            lower.append(lower[-1] + c)
        for line in open(cover_file):
            if line.startswith("#") or not line.strip():
                continue
            f = line.split()
            B, singles, cert = int(f[0]), int(f[3]), int(f[4])
            if B - 1 > depth:
                break
            lo, hi = 1 + lower[B - 1], 1 + upper[B - 1]
            assert L[B - 1] <= singles <= O[B - 1] and lo <= cert <= hi, (B, singles, cert)
            print(f"{B:2d} {L[B-1]:11d} {singles:11d} {O[B-1]:11d} "
                  f"{lo:11d} {cert:11d} {hi:11d}  {cert / hi:.3f}")
        print("(all four inequalities hold on every line)")

    def normalised(counts, j):
        return log2_int(counts[j]) - h * j + 1.5 * math.log2(j)

    print("\ndepth j   log2 O(j) - h j + 1.5 log2 j   growth of O per wire over the last 8")
    for j in (12, 16, 20, 24, 28, 32, 36, 40, 60, 80, 120, 160, 240, 320, 480,
              640, 960, 1280, 1920, 2560, 3840):
        if j > depth:
            break
        rate = (log2_int(O[j]) - log2_int(O[j - 8])) / 8
        print(f"{j:6d}   {normalised(O, j):7.3f}   2^{rate:.4f}")

    print("\nmin and max of log2 count - h j + 1.5 log2 j over a range of depths j,")
    print("and the mean growth per wire across the range")
    print("range             O: min    max    growth     L: min    max    growth")
    for lo, hi in ((20, 40), (160, 320), (640, 1280), (1280, 2560), (2560, 3840)):
        if hi > depth:
            break
        cells = []
        for counts in (O, L):
            vals = [normalised(counts, j) for j in range(lo, hi + 1)]
            rate = (log2_int(counts[hi]) - log2_int(counts[lo])) / (hi - lo)
            cells.append(f"{min(vals):6.3f} {max(vals):6.3f}   2^{rate:.4f}")
        print(f"{lo:5d} .. {hi:5d}     {cells[0]}     {cells[1]}")


if __name__ == "__main__":
    main()
