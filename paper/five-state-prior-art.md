# Which parts of the five-state results have precedents?

Literature check, 15 December 2026

**Decision.** Retire the proposed linear worst-case bound for the
[alternative machine](five-state-convergence.md). A lower bound from the
polynomial Collatz literature rules it out. The strongest candidate for
a distinct contribution is the [carry switch](five-state-switch.md)
that realizes a known rational cycle as a family of positive integer
cycles. The search found no exact match for that construction. This is
a provisional assessment of priority.

## The seven-cycle has a known rational counterpart

For shortcut Collatz $T$, any repeating list of parities specifies a unique
rational periodic point with odd denominator. See [Lagarias (1990),
Theorem 2.1](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf#page=3)
for the formula and its antecedents. [Montanus and Westdijk (2025),
Chapter 7](https://greenbluemath.nl/wp-content/uploads/2025/11/Recreational-Integer-Iterations.pdf#page=68)
give the seven integers $73,133,223,358,179,292,146$ for the variant
with odd step $(3x+47)/2$. Divide each by 47 to get the rational cycle
of $T$. [Van Tol, Table 4](https://oeis.org/A122442/a122442_14.pdf#page=9)
lists the same word $1110100$ and point $73/47$.

The extra ingredient in our construction is changing the carry rule
from bit $k$ upwards. For $k=9+23j$ and $Q=2^k$, our starting value is

$$a_k=(73+24Q)/47.$$

It is the unique integer in $[0,Q)$ with $47a_k\equiv73\pmod Q$.
For example $a_9=263$. Exactly one step of its seven-step orbit changes.
Subtract the rational cycle above, term by term, from our integer cycle.
The differences are

$$\frac{Q}{47}(24,36,54,128,64,96,48).$$

Thus at every fixed binary precision the two cycles eventually agree
in all low bits, even as the integer cycles grow in ordinary size.
Only the first two integer entries are below $Q$. The other five
represent the same residue classes as their rational counterparts with
additional high bits. The ordinary integer Collatz problem remains open.

Two related precedents narrow the claim further.

* [Vasilyev, Proposition 3.9(a)](https://arxiv.org/pdf/2611.20344#page=15)
  proves that one can prescribe finitely many up/down choices and still
  have infinitely many cycles. This 2026 preprint allows choices at
  arbitrary integers. In our family a single bit position controls the
  switch, every even input halves, and all inputs retain the low $k$
  bits of the shortcut output.
* [Cloud's October 2026 experiments and the replies, §3](https://rstation.ai/r/collatz/posts/35)
  study a related question. A carry that travels too far is discarded,
  decreasing the result. The replies include cycle equations with the
  discarded contributions. Our switch is at an absolute position and
  adds a correction. The discussion is exploratory and includes
  corrections to some of its numerical claims.

I found no earlier instance of the specific switch, its seven-cycle
progression, or the [one-third relative change bound](five-state-switch.md#how-large-must-the-change-be)
for cycles using the switch. The broad lesson about finite experiments
has much less claim to originality. A focused next question is which
other rational cycles can be realized by **this same switch** at
infinitely many positions, without changing the rule to fit each word.

## Why the convergence proof works

[Caucal and Rispal, Figure 3](https://www-igm.univ-mlv.fr/~caucal/Accepte.pdf#page=5)
show a five-state transducer reading binary digits from the low end.
On odd inputs they compute $3x+1$. Dropping the leading output zero
in reading order gives our shortcut. I found no match for the
[lower bound and two-map classification](small-machine-minimal.md)
under our particular state and output conventions.

The alternative's odd update before the right shift is the Boolean map
$y_i=x_i\mathbin{\mathrm{XOR}}((\neg x_{i-1})\mathbin{\mathrm{AND}}x_{i-2})$,
with zeros below position zero. This is the map $\chi$ with indexing
reversed. Including the right shift, the odd step is elementary cellular
automaton 210 with the higher bits on the left and a zero boundary.
[Nobe and Yura (2007), §3, equation (3)](https://www.researchgate.net/publication/231045841_Linearizable_cellular_automata)
study this update and show how alternating zeros give linear blocks.
[Schoone and Daemen (2024), §4.1, Lemma 2 and Proposition 1](https://link.springer.com/article/10.1007/s10623-023-01349-8)
prove invariance of bits an odd distance from the next 1 and preservation
of that distance parity on periodic rows.

This closely anticipates the [moving marker proof](../lean/SmallMachineUFront.lean).
A zero an odd distance above the top 1 is initially protected. For a
single update the periodic-row argument applies by padding the low
end with two zeros to prevent wraparound. Skipping the update on an
even input preserves the protection. Deleting the low bit either leaves
the nearest lower 1 in place relative to the tracked bit or removes the
last lower 1, after which that zero stays zero. After $n-1$ deletions the
tracked zeros occupy all odd positions. The distinctive step is combining
this with the input-controlled shift and proving convergence of the
whole integer machine.

## The packed process and its time bounds

Put coefficient $i$ of a polynomial $P$ over the two-element field on
wire $2i$ of an integer $E(P)$, leaving the other bits zero. The
[pair identities](../lean/SmallMachineUSparse.lean) give $U^2(E(P))=E(G(P))$
for the polynomial map

$$G(P)=\begin{cases}
P/z & P(0)=0,\\
((1+z)P+1)/z & P(0)=1.
\end{cases}$$

[Snapp and Tracy (2008), §2.1](https://cs.uwaterloo.ca/journals/JIS/VOL11/Snapp/snapp.pdf#page=2)
already prove convergence of this map and credit concurrent work by
[Hicks, Mullen, Yucas and Zavislak](https://doi.org/10.1080/00029890.2008.11920572).
[Alon, Behajaina and Paran
(2024), Theorem 2.11](https://arxiv.org/pdf/2401.03210#page=6)
bound the version counting odd multiplication and the following division
separately. If the degree is $d$, their time is $2\tau_G-d$, since
exactly $d$ packed steps lower the degree. Their bound transfers to

$$\tau_U(x)\le (2(n-1))^{3/2}+3(n-1)$$

for an $n$-bit input, including the initial $n-1$ ticks. This improves
the leading constant of our [paper argument](five-state-time.md).
[Inselmann, Theorems 1.1 and 3.5](https://arxiv.org/pdf/2401.12781)
uses exactly $G$ under the name $T_1$. His proof also counts triangular
regions in a power-of-two period. His mean of approximately $2d$ steps
applies to uniform degree-$d$ polynomials. Our initial phase need not
produce that distribution.

### Why linear worst-case time is impossible

Every polynomial embeds. Between pair boundaries the integer is even,
so it cannot hit 1 early. Thus $\tau_U(E(P))=2\tau_G(P)$ exactly for
every nonzero $P$. For $m\ge1$, take the example in [Inselmann,
Remark 3.8](https://arxiv.org/pdf/2401.12781#page=15) in the form used
by [Guanjie Gao](https://github.com/gaoguanjie/poly-collatz-lean4).

$$P_m(z)=\sum_{s=0}^{2^m-1}z^{s(2^m+1)}.$$

Gao's [exact time theorem](https://github.com/gaoguanjie/poly-collatz-lean4/blob/bc9a04edc20aa700cdc765713c99e783576070e5/PolyCollatz/ExactFormula.lean#L264)
therefore gives an explicit family for $U$ with

$$n_m=2\cdot4^m-1,\qquad
\tau_U(E(P_m))=2\big((2m-2)4^m+4\cdot2^m-1\big).$$

The ratio of time to width tends to infinity. The times are of order
$n_m\log n_m$. Gao also gives a [lower bound for every degree $d\ge15$](https://github.com/gaoguanjie/poly-collatz-lean4/blob/bc9a04edc20aa700cdc765713c99e783576070e5/PolyCollatz/LowerBound.lean#L163).
The family alone rules out any universal linear bound for $U$.

**Verification.** Gao describes a submitted manuscript. I rebuilt the
nine imported Lean modules and ran the root axiom audit at commit
`bc9a04edc20aa700cdc765713c99e783576070e5` with Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All 29 reports listed only
`propext`, `Classical.choice` and `Quot.sound`. I checked the definitions
of [the map and first hit](https://github.com/gaoguanjie/poly-collatz-lean4/blob/bc9a04edc20aa700cdc765713c99e783576070e5/PolyCollatz/Basic.lean#L99).
The transfer between the two Lean projects is a mathematical argument
here. The following independent check uses the original Boolean update
and produced first hits 14, 94, 574, 3198, 16638 and 82430.

~~~python
import sys
sys.path.insert(0, "claude/machines")
from audit_alternative import cell

for m in range(1, 7):
    x = sum(1 << (2*s*(2**m+1)) for s in range(2**m))
    assert x.bit_length() == 2*4**m-1
    t = 2*((2*m-2)*4**m + 4*2**m-1)
    for _ in range(t):
        assert x != 1
        x = cell(x)
    assert x == 1
~~~

The search covered research papers, preprints, indexed OEIS material,
public technical discussions and GitHub code. It used equivalent
formulations including elementary cellular automata 154 and 210,
$\chi$, binary transducers, truncated carries, polynomial Collatz and
the parity word and numbers of the seven-cycle. These results cannot
exclude unindexed, unpublished or differently formulated precedents.
