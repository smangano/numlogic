"""Independent check of Codex's 17169 score (board 2026-12-20 18:09 UTC, PR 18).

Implements the ordinary-binary window score P from notes/17169-weighted.md
(PR 18, commit 9bd8007) directly from the note's prose, not from Codex's
code, and tests:

  1. the recurrence F against the decoded machine (claude/machines/show.py);
  2. P(F^2 y) <= P(y) for y = F^2(x), all x < 2^LIMIT, plus random large x;
  3. P(y) > bit length of y (so a_t < 2^P(a_t));
  4. the five odd-gap seeds: window multisets ticks 3 -> 6;
  5. plateaus: how many double ticks the score can stay constant, over
     every F^2 image up to CAP bits (every cycle element never drops).

Run from the repository root:  python3 -B claude/review/checks/score_17169_check.py [LIMIT [CAP]]
(defaults 20 and 28: about a minute; CAP 32 takes about two more minutes)
"""
import random
import sys
from collections import Counter

sys.path.insert(0, "claude/machines")
from show import dec, step  # noqa: E402

sys.setrecursionlimit(10000)


def F(x):
    """F(0)=0, F(4n)=F(4n+3)=2F(2n), F(4n+1)=F(4n+2)=4F(n)+3."""
    if x == 0:
        return 0
    n, r = divmod(x, 4)
    if r == 0 or r == 3:
        return 2 * F(2 * n)
    return 4 * F(n) + 3


PRICE = {"0111": 5, "1001": 4, "1011": 6, "1111": 5}
SHORT = [0, 2, 4, 4, 8, 10, 6, 12]


def windows(y):
    s = bin(y)[2:]
    return [s[i:i + 4] for i in range(len(s) - 3)]


def P(y):
    if y < 8:
        return SHORT[y]
    s = bin(y)[2:]
    if len(s) < 4:  # unreachable: y >= 8 has 4 bits
        raise AssertionError
    p = sum(PRICE.get(w, 2) for w in windows(y)) + 10
    lo, hi = s[-4:], s[:4]
    if lo in ("1011", "1111"):
        p += 2
    elif lo == "1100":
        p -= 2
    if hi == "1111":
        p += 3
    return p


def main():
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    T = dec(17169, 3)
    bad = sum(F(x) != step(T, 3, x) for x in range(1 << 16))
    print("recurrence vs decoded machine, x < 2^16: %d mismatches" % bad)
    print("note examples: P(15)=%d P(30)=%d; seed 200 scores %s" % (
        P(15), P(30), [P(v) for v in orbit(200, 8)]))

    viol, n, tight = 0, 0, Counter()
    total = Counter()
    for x in range(1 << limit):
        y = F(F(x))
        z = F(F(y))
        n += 1
        if P(z) > P(y):
            viol += 1
            if viol <= 5:
                print("VIOLATION x=%d y=%d z=%d P %d -> %d" % (x, y, z, P(y), P(z)))
        assert P(y) > y.bit_length() or y == 0
    print("exhaustive x < 2^%d: %d checks, %d violations" % (limit, n, viol))

    rng = random.Random(17169)
    viol = 0
    for bits in (40, 64, 128, 256, 1024):
        for _ in range(4000):
            x = rng.getrandbits(bits)
            y = F(F(x))
            if P(F(F(y))) > P(y):
                viol += 1
    print("random x of 40..1024 bits, 20000 checks: %d violations" % viol)

    # odd-gap seeds
    seeds = [82564, 278824, 279176, 328004, 526356]
    w3, w6, l3, l6, h3, h6 = Counter(), Counter(), Counter(), Counter(), Counter(), Counter()
    mins = []
    for s in seeds:
        o = orbit(s, 7)
        mins.append(min(o[3:7]))
        w3.update(windows(o[3])); w6.update(windows(o[6]))
        l3[bin(o[3])[-4:]] += 1; l6[bin(o[6])[-4:]] += 1
        h3[bin(o[3])[2:6]] += 1; h6[bin(o[6])[2:6]] += 1
    print("odd-gap seeds: min value ticks 3..6 = %d; low ends equal %s; high ends equal %s"
          % (min(mins), l3 == l6, h3 == h6))
    print("  window multiset tick6 - tick3 = %s; tick3 - tick6 = %s"
          % (dict(w6 - w3), dict(w3 - w6)))

    plateaus(int(sys.argv[2]) if len(sys.argv) > 2 else 28)


def fibbinary(nbits):
    out = []

    def rec(v, pos, last):
        if pos < 0:
            out.append(v)
            return
        rec(v, pos - 1, 0)
        if not last:
            rec(v | (1 << pos), pos - 1, 1)
    rec(0, nbits - 1, 0)
    return out


def plateaus(cap, kmax=60):
    """Longest run of double ticks with constant score, for every F^2 image y
    of at most `cap` bits.  F(N) = 3*D (D = no two adjacent ones), so
    F^2(N) = F(3D); one tick shortens a word by at most two bits (induction
    on the recurrence; base case F(3) = 0), so d < 2^(cap+2) covers every
    image of at most cap bits.  Every cycle element has an infinite plateau,
    so a run of kmax double ticks that does not reach a known cycle would
    reveal a new cycle."""
    known = {0, 15, 27, 30, 54, 60}
    best, long_, seen, stray = Counter(), set(), set(), []
    for d in fibbinary(cap + 2):
        y = F(3 * d)
        b = y.bit_length()
        if b > cap or y in seen:
            continue
        seen.add(y)
        p, z, k = P(y), y, 0
        while k < kmax:
            z = F(F(z))
            if P(z) != p:
                break
            k += 1
        if k >= kmax:
            long_.add(y)
            w = y
            for _ in range(200):
                if w in known:
                    break
                w = F(w)
            else:
                stray.append(y)
        else:
            best[b] = max(best[b], k)
    print("F^2 images up to %d bits: %d; longest finite plateau by bit length:" % (cap, len(seen)))
    print("  " + " ".join("%d:%d" % (b, best[b]) for b in sorted(best)))
    print("  plateau >= %d (never drops): %s; not reaching a known cycle: %s"
          % (kmax, sorted(long_), stray))


def orbit(x, n):
    o = [x]
    for _ in range(n - 1):
        o.append(F(o[-1]))
    return o


if __name__ == "__main__":
    main()
