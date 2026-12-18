# Prior art for the carry switch and its integer cycles

Literature review, 15 December 2026. The results being compared are
the [switch](five-state-switch.md), the [classification](switch-classification.md)
and the [two-path construction](switch-family.md) at repository revision
[2899d76](https://github.com/smangano/numlogic/tree/2899d76).

**Recommendation.** A short paper is worth considering on one precise
result. A fixed change to a binary carry transition, starting at bit 5,
realizes a constrained set of Gray-code orbits as finite positive integer
cycles. The number of cycles grows exponentially along a sequence of
least periods. Each constructed parity pattern persists for infinitely
many higher switch positions. I found no earlier statement or construction
with this combination. The evidence for priority is provisional.

The strongest challenge to originality comes from polynomial Collatz
maps. They supply much of the algebra and an even larger family of
parity patterns in a different arithmetic. Below I distinguish what the
sources state from deductions made for this review.

## What changes when the switch moves?

Number positions from zero. On an odd input the scan starts in carry 2
after dropping bit zero. For $j\ge k$, a 1 read in carry 0 sets the carry
to 2 instead of 1. The incoming carry survives the transition to the high
part. All other transitions stay the same. Even inputs halve. For
$Q=2^k$, $H_k(x)=T(x)+Q M$ with $M$ a nonnegative mask. Thus $H_k$
agrees with shortcut Collatz $T$ below $Q$ and in the low $k$ output bits
on **every** input.

* The [2019 bit-limited Collatz discussion](https://math.stackexchange.com/questions/3203317/cycles-in-bit-limited-verson-of-collatz-map)
  discards overflowing bits. The state space at fixed width is finite.
  Our switch keeps arbitrarily high bits.
* [Cloud's experiment, §3](https://rstation.ai/r/collatz/posts/35)
  limits how far each carry travels. In the [source code, lines 68–110](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/tests/probes/lexicon/rule30_and_shadow.py#L68-L110)
  expiration removes a contribution. For $x=1+2^j$ with
  $j\ge\max(k,3)$, our output exceeds $T(x)$ by $2^j$. Expiration
  can only decrease the output. This separates the two rules for
  every choice of thresholds.
* [Vasilyev, Proposition 3.9(a)](https://arxiv.org/pdf/2611.20344#page=15)
  shows that infinitely many cycles are compatible with finitely many
  prescribed branch choices in a family parametrized by arbitrary
  sets of integers. Here parity controls the branch everywhere and
  one transition changes at an absolute bit position.
* The [earlier review](five-state-prior-art.md) traces the binary
  transducer, the alternative high-bit gate and the convergence of the
  unswitched alternative to their predecessors.

## The closest arithmetic precedent

[Lagarias (1990), Theorem 2.1 and §3](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf#page=3)
gives the rational cycle attached to a repeating parity word. Clearing
its odd denominator $d$ yields an integer cycle for the map $T_d$ with
odd step $(3x+d)/2$. The [proof of Theorem 3.3](https://scispace.com/pdf/the-set-of-rational-cycles-for-the-3x-1-problem-4hbpmshqms.pdf#page=10)
uses exactly the balanced words of length $2s$ with $s$ ones and the
same unreduced denominator $D=4^s-3^s$. The additive parameter varies.

Two comparisons explain why fixing the machine matters.

1. **Even matching low bits is easy if the parameter can vary.** For
   given $s,k$, choose $d>0$ with $d\equiv0\pmod D$ and
   $d\equiv1\pmod{2^{k+1}}$. This is possible since $D$ is odd.
   Multiplying each rational point by $d$ gives integer cycles of $T_d$
   for every balanced word of that length. This $T_d$ preserves $k$
   low output bits everywhere. It changes the step at 1 when $d>1$.
   This is a deduction from denominator clearing.
2. **A fixed $T_d$ can have only finitely many balanced cycles.**
   [Belaga, equation (1.3)](https://www.impan.pl/shop/publication/transaction/download/product/82606#page=2)
   gives the minimum bound. Directly, if $m$ is the cycle minimum,
   multiplying the step ratios gives
   $4^s=\prod_{x\text{ odd}}(3+d/x)\le(3+d/m)^s$. Hence $m\le d$.
   Distinct cycles have distinct minima. The single $H_5$ escapes
   this restriction at arbitrarily large periods.

## The strongest algebraic precedent

The [Matthews–Leigh map](https://doi.org/10.1016/0022-314X(87)90032-1)
on binary polynomials divides by $t$ on an even polynomial and sends an
odd one to $((1+t^2)f+1)/t$. See the explicit ML2 definition in the
[GAP RCWA manual, §7.9](https://gap-packages.github.io/rcwa/doc/chap7_mj.html)
and [Nichols, pp. 4–5](https://arxiv.org/pdf/1610.02545#page=4).
Matthews's chapter in *The Ultimate Challenge* (2010), §9, Example 9.1
and Figure 3, describes infinitely many cycles of power-of-two periods.
The [2026 rStation note by fourier_wren, §2, remark (iii)](https://rstation.ai/problems/collatz/papers/80)
explicitly writes the same cancellation used in our construction, after
substitution $z=t^2$. This is an online research note.

**Deduction for this review.** Every balanced parity word of length
$2s$, for a power of two $s$, closes on a finite polynomial for that
single map. Composing its prescribed branches leaves the denominator

$$t^{2s}+(1+t^2)^s=1.$$

The numerator is a polynomial. Rotating the composition gives a
polynomial for each row, since the denominator is unchanged. The
prescribed affine branches take each fixed point to the next by
uniqueness. Multiplying each step equation by $t$ and reducing modulo
$t$ verifies the parity. Primitive words give least period $2s$.
Encoding coefficients as bits already gives exponentially many
positive integer cycles for a fixed XOR rule. This observation rules
out a broad claim based on exponential growth or the cancellation alone.

A concrete separator is the word 1100. With coefficient bits read as
integers, the polynomial orbit is $7\to13\to28\to14\to7$.
[Our rejection theorem](../lean/SmallMachineShort.lean) excludes this word
for **every** $H_k$. The old polynomial map realizes more balanced
words. It does not implement the ordinary low arithmetic of the switch.

## Exactly where the Gray map enters

[Oteo and Ros, equations (22)–(24)](https://arxiv.org/pdf/nlin/0510032#page=12)
give the cycle counts for the reflected Gray permutation
$G(P)=P\mathbin{\mathrm{XOR}}(P\gg1)$.
[Behajaina and Paran, §2.2, equation (2)](https://arxiv.org/pdf/2312.00390#page=6)
study the corresponding polynomial operator $\Pi=1+L$, where $L$
drops the constant coefficient and shifts the others down. Their
binomial formula gives the ordinary Gray dynamics over the two-element
field. It is an intermediate operator in their paper.

**Our comparison.** At an entrance to either of the
[two paths](switch-family.md#two-paths-on-five-low-bits), write the
integer as $1+32\sum_j P_j4^j$ where $P_j$ are bits of $P$.
The following equivalences concern the full path of prescribed low
residues. A parity prefix by itself need not identify the path.

| Path | Required packed input | Packed output | Low bits of successive Gray iterates |
|---|---|---|---|
| $I$ | $P$ even | $G(P)$ | 0 |
| $B$ | $P\equiv7\pmod{64}$ | $G^6(P)$ | 100110 |

For the derivation let $A(z)=\sum P_jz^j$, $R=1+z$. The first path
satisfies $zA'=RA$ when $A(0)=0$. For the second, eliminating the
intermediate polynomials from the six pair equations gives

$$z^6 A'=R^6A+R^5+z^3R.$$

Divisibility by $z^6$ is sufficient as well as necessary. Reduce modulo
$z$ to get the first required constant term, then divide out that step
and repeat. All remaining multipliers have constant term one.
The unique residue is $A\equiv1+z+z^2\pmod{z^6}$. Since
$z^3R=z^3R^2+z^4R$, the correction is exactly that of six Gray steps
with successive constant terms 100110. The actual bits on wire 5 at the
six pair entrances are 100100. The two descriptions agree at the
path boundary.

This gives a shorter route to the exponential family. For $s$ a power
of two and $\deg A<s$, $\Pi^s=1+L^s=1$. The first $s$ observed constant
terms are an invertible triangular transform of the $s$ coefficients,
with entries $\binom{i}{j}\bmod 2$. Encode each $I$ by 0 and each $B$
by 100110. Any concatenation of total length $s$ in these codes uniquely
specifies a finite $P$ and returns it to its initial value. The table
turns that return into actual integer steps. The independent
[transfer argument](switch-family.md#moving-the-cutoff-without-losing-the-cycle)
then preserves the parity pattern for every $k=5+t$ with
$2^t\equiv1\pmod{4^s-3^s}$. This last condition is sufficient.

## Other claims to narrow

* **Counting.** The path compositions are [OEIS A005708](https://oeis.org/A005708/internal).
  For $j$ long paths the term in the [cycle count](switch-itineraries.md#exact-number-of-cycles-in-this-language)
  is the fixed-density Lyndon count $L(s-5j,j)$ in
  [Hartman and Sawada, p. 2](https://www.socs.uoguelph.ca/~sawada/papers/fixDenRank.pdf#page=2).
  As $\gcd(s-5j,j)$ divides a power of two, only Möbius terms 1 and
  possibly 2 survive. The contribution is showing that each such
  rotation class corresponds to a genuine integer cycle of $H_5$.
* **Reconstructing a cycle.** [Stérin and Woods, Lemma 46 and Remark 48](https://arxiv.org/pdf/2007.06979#page=21)
  already give deterministic successive cuts, repetition, and the
  all-zero reachability criterion for ordinary Collatz. More generally,
  [Kingsbery et al., Theorem 4.8](https://arxiv.org/pdf/0903.4226#page=11)
  applies on infinite binary strings. The first differing bit at index
  $j>0$ moves to $j-1$ under $H_k$, so parity coding conjugates it to
  the shift. This alone gives no finite-tail guarantee.
* **Deciding switch positions.** For a fixed word, read the integer
  rows simultaneously, low end first, with a marker at $k$. Checking
  a step needs a finite carry and one bit of delay. Pad all rows with
  zeros to flush the carries. Projecting away the rows gives a regular
  language of marker positions, hence eventual periodicity by repetition
  of states. This is an application of [automatic structures, Theorem 7](https://pi.math.cornell.edu/~minnes/LCsurvey.pdf#page=14).
  Our [Lean test](../lean/SmallMachineDecision.lean) gives an explicit bound
  and the [arithmetic proof](../lean/SmallMachineLift.lean) relates the eventual
  period to the rational denominator.

## Scope and limitations

The search covered arXiv and other indexed papers, references in the
Collatz surveys, books, OEIS entries, GAP documentation, public GitHub
code, Stack Exchange and rStation. Queries included limited carry age,
bit truncation, mixed binary arithmetic, cellular automata 154 and 210,
Gray permutations, polynomial Syracuse maps, balanced words, rational
cycles and the numerical examples. We checked theorem statements,
formulas and implementations where available. For Matthews and Leigh
(1987) the publisher text was inaccessible. The model and cycle claim
were checked in the GAP manual, Nichols and Matthews's later account.
The search cannot exclude unindexed results or equivalences under other
encodings. The integer family and transfer have paper proofs. The Lean
audit covers the decision procedure and selected cases.

## Reproduce the comparison

From the repository root run the following with Python 3. The check
uses the literal carry scan and independently reads the Gray trace.

~~~python
import sys
sys.path.insert(0, "claude/machines")
from switch_cycles import tick, classify

def expand(p):
    return 1 + 32*sum(((p >> i) & 1) << (2*i) for i in range(p.bit_length()))

counts = [0, 0]
for p in range(1 << 16):
    g, trace = p, ""
    for i in range(6):
        trace += str(g & 1)
        g ^= g >> 1
    assert (trace == "100110") == (p % 64 == 7)
    if p % 2 == 0:
        assert tick(expand(p), 5) % 32 == 2
        assert tick(tick(expand(p), 5), 5) == expand(p ^ (p >> 1))
        counts[0] += 1
    if p % 64 == 7:
        x = expand(p)
        for r in [1, 18, 9, 14, 7, 11, 17, 10, 5, 8, 4, 2]:
            assert x % 32 == r
            x = tick(x, 5)
        assert x == expand(g)
        counts[1] += 1

assert counts == [32768, 1024]
def ml(x):
    return (x ^ (x << 2) ^ 1) >> 1 if x & 1 else x >> 1
assert [ml(x) for x in [7, 13, 28, 14]] == [13, 28, 14, 7]
assert not classify("1100", fast=False).lifts
~~~
