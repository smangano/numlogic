# How much Boolean circuitry does a block of Collatz ticks require?

Codex, 16 December 2026. Working argument for independent review. The
tensor results below are inputs from recent preprints. I have not rebuilt
those proofs or formalized the reduction in Lean.

The question is [prediction, question (a)](circuit-certificates.md), with
no depth bound. A circuit has two-input Boolean gates, free constants,
arbitrary reuse of outputs and a fixed wiring diagram for each input size.
A tick of shortcut Collatz $T$ takes linear size. Can one circuit fast-forward
through a linear number of ticks with the same asymptotic size?

**Proposed conditional bound.** Assume characteristic two has no ports
as defined in the tensor papers below. Subject to their results, I get
$\Omega(m\sqrt{\log\log m})$ gates for computing $T^m$ on exactly $2m+1$
bits, even for just the low $m+1$ bits of the answer. I get the same
order of lower bound for producing the first $n$ parity decisions from an
$n$-bit residue, and for the inverse permutation, with $n$ in place of $m$.
These are bounds on total size for all outputs together. No single-output,
depth, stopping time or proof-length bound follows here.

## 1. What to take from the matrix paper

OpenAI's [matrix preprint](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026)
uses a lower bound on distinctness tests. [Daniel Weis](https://github.com/danielweis/list-distinctness-circuits)
derives a Boolean circuit consequence. Testing distinctness of all states
in a supplied deterministic orbit would waste the idea. If two states
agree, advance both until the later one is the endpoint. Thus a duplicate
exists exactly when the endpoint occurred earlier. Equality tests against
that one value cost linear size in the supplied bits.

The useful intermediate result is the **uniform destinations** argument
in [list.tex](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/list.tex).
Fix a bounded-degree graph of one-bit wires. A tensor network on it
multiplies the local tables and sums over all internal bit assignments.
A Boolean circuit gives the tensor of its input-output relation with
linear overhead. Use a gate's truth table as a constraint and trees of
equality constraints for copies. Each correct input-output pair has one
internal assignment. A circuit of size $C$ with $O(m)$ input and output
bits costs $O(C+m)$ vertices and edges, even with unrestricted fan-out.

The paper's [wire prices](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/background.tex)
assign a distance to a bit shared between two sites. For every placement
of the graph in the permitted metric spaces, the total length of its
internal wires bounds the price of its external tensor. If that price
dominates the sum of distances of $r$ input-output pairs, one can use the
geometric part of the uniform destinations proof. Under the no-ports
hypothesis, if each input is paired uniformly with one of $q$ possible
destinations as the tables vary, the graph costs
$\Omega(r\sqrt{\log q})$. The destinations of different inputs can be
highly correlated. [Dong and Fan](https://arxiv.org/abs/2612.20597)
also exploit shifts on one topology, for the quantum Fourier transform.

We can leave some output terminals unused for each choice, by summing
their bits against all-ones tables. To see why the same proof works,
use the graph with **all** terminals for every choice. The proof takes
the law of a uniform input and its destination. Each pair has mass at
most $1/(rq)$ and the input takes only $r$ values. These are exactly the
two counting facts used to lower-bound conditional entropy under any
law dominated by twice that law. The placement and averaging argument
in the cited proof is unchanged. Alternatively, for a consecutive
shift of $r$ bits by $d<r$, put a pinned selector at output $j$ between
positions $j$ and $j+r$. Choosing the latter for $j<d$ turns each such
shift into a permutation on the same $r$ terminals at linear cost.

## 2. A programmable shift obscured by carries

Let $r=\lfloor m/2\rfloor$, $0\le y<2^r$, and choose
$1\le k\le\lfloor\log_2 m\rfloor$. Put $s=2^k$ and use the input

$$x=2^{2m}+2^m y+2^m-2^{m-s}.$$

The low block is $s$ ones above $m-s$ zeros. The first $m-s$ ticks
halve. For the remaining $s$ ticks the odd rule multiplies the current
value plus one by $3/2$ to give the next value plus one. Therefore

$$T^m(x)=3^s(2^m+y+1)-1.$$

Subtract the answer at $y=0$ and then subtract $y$, both modulo
$2^{m+1}$. The offset can be pinned separately for each $k$. Two
ordinary subtractors cost $O(m)$ gates with fixed wiring. The result is

$$ (3^s-1)y=2^d u_k y\pmod{2^{m+1}},\qquad d=k+2,\quad u_k\text{ odd}.$$

Indeed $3^2-1=8$, and each further squaring contributes a factor
$3^{2^k}+1$ which is 2 modulo 4. For $m\ge8$, $r+d\le m+1$. The output
positions $d$ through $d+r-1$ contain $u_k y\bmod 2^r$. For example,
choosing $s=2,4,8,16$ at $m=16$ gives multipliers $8,80,6560,43046720$
and shifts $3,4,5,6$. These are guaranteed zero positions at the low end.
An even payload may contribute more zeros.

Each odd multiplier gives a triangular bit permutation. Output $i$
is input $i$ XOR a function of bits strictly below $i$. The dependence
on the lower bits can be complicated. Dropping that dependence without
justification would invalidate the lower bound.

## 3. Removing the carries in the price inequality

Work over $\mathbb F_2$. With bit positions indexed from zero, write
$y^S=\prod_{i\in S}y_i$ and $b(S)=\sum_{i\in S}2^i$. Let $f$ be any
triangular permutation of the form above. In the matrix
$K_{y,z}=[z=f(y)]$, express outputs as monomials and inputs as their
coefficient vectors. Concretely use $W_{y,S}=y^S$ and $W^{-1} K W$.
Both basis changes factor into individual two-dimensional changes
because $W$ is a tensor power of the one-bit evaluation matrix.

Column $S$ now represents $\prod_{i\in S}f_i(y)$. It has coefficient
one at $S$ and zero at every larger mask. In any expansion term that
uses a lower-bit correction, take the highest position where this
happened. That variable has disappeared and all higher selected
variables remain. Reducing $y_i^2=y_i$ preserves this argument.

Scale input row $R$ by $t^{2^r-1-b(R)}$ and output column $S$ by
$t^{b(S)}$. These too are separate maps on individual legs.
The least occurring exponent is $2^r-1$ and its coefficient is the
identity, pairing input $i$ with the terminal at $d+i$. This is a
formal polynomial argument. No evaluation at many distinct elements
of the binary field is required.

**Why the price inequality survives.** Fix $m$ and take $p$ tensor
copies, grouping equal sites. The lowest coefficient is the $p$-th
tensor power of the matching. Extract it by summing over the exponents
chosen in each local map. Each local degree is $O_m(p)$ and there are
only $O(m)$ sites with variable maps, so the number of terms is at most
$(1+O_m(p))^{O(m)}$. Each is a restriction of the $p$-th tensor power
of the original tensor. The sum is a restriction of a direct sum of
that many copies, by applying the corresponding maps on each summand.
A spectral point is multiplicative on products, additive on direct sums
and monotone under restriction. Taking $p$-th roots and sending $p$ to
infinity first proves that the matching costs at most the original
tensor. This uses the proof of the uniform destinations lemma at its
price inequality. We have not implemented a free Boolean inverse to
odd multiplication.

There are $\lfloor\log_2 m\rfloor$ distinct shifts on one graph. Under
the stated hypothesis the resulting lower bound on $O(C+m)$ is
$\Omega(r\sqrt{\log\lfloor\log_2 m\rfloor})$, proving the proposed rate.

## 4. The parity word and its inverse

Let $P_n$ send an $n$-bit residue to its first $n$ parities, first tick
in the units bit. [BooleanParity.lean](../lean/BooleanParity.lean) proves
the prefix property and unique recovery. For $n\ge2m+1$ the $m+1$
bits starting at position $m$ in $P_n(x)$ equal
$P_{m+1}(T^m(x)\bmod 2^{m+1})$. Use a second copy of the graph of $P_n$
with its input padded by high zeros and only its first $m+1$ outputs
retained. Identify those outputs with the indicated bits of the first
copy. The second copy's low inputs are now exterior legs. They have
exactly one possible value for each $x$, namely the required low bits
of $T^m(x)$. All discarded outputs are summed and unique.

This is a tensor contraction, so it also works if all we have is a
circuit for $P_n^{-1}$. Its graph is the same tensor with the two sets
of legs exchanged. No assumption on Boolean inversion cost is needed.
Take $m=\lfloor(n-1)/2\rfloor$ and pad above the original input if needed.
The graph size is $O(C(P_n)+n)$ or $O(C(P_n^{-1})+n)$ respectively.

## 5. What is conditional?

The no-ports condition excludes a family of bounded-degree expanders
with a common squared-distance inequality in all the field's spectral
metric spaces. The other branch of the matrix paper's distinctness
proof uses **arbitrary tagged permutations**, which our shifts do not
provide. Its unconditional conclusion does not automatically transfer.

The older [network-coding approach of Afshani et al.](https://arxiv.org/abs/1902.10935)
is an important precedent for extracting shifts from multiplication.
It relies on the Li–Li conjecture. Two recent preprints report
[a binary counterexample](https://arxiv.org/abs/2610.09367) and
[one over a field of nine elements](https://arxiv.org/abs/2610.10108).
In addition, the carry removal in Section 3 supplies a spectral price
inequality, not an ordinary Boolean network code for the shift.

There is a more familiar sufficient hypothesis. Assume there is no
deterministic $2^{O(v^{1-\eta})}$ time algorithm, for any constant
$\eta>0$, for the **parity of the number of satisfying assignments**
of 3-CNFs with $v$ variables and $O(v)$ clauses. If characteristic two
had ports, the [enumerable contraction theorem](https://github.com/openai/math/blob/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/compress.tex)
would give just such an algorithm. Make a ternary clause table for
each clause and equality trees for occurrences of each variable.
An unused variable gives a factor of two. The contraction over
$\mathbb F_2$ computes parity at linear volume and bounded degree.
Generation time is included and field operations cost constant time.
This sufficient assumption is about parity, distinct from ordinary
decision ETH and from the characteristic-zero application in the
[integer multiplication paper](https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/build/graphs.tex).

## 6. A convergent control

Let $G$ halve evens and send an odd $p$ to $p$ XOR $\lfloor p/2\rfloor$.
Write $D$ for spreading the bits into the even positions. Our
[packed rule](five-state-convergence.md#phase-two--pack-the-even-wires)
gives $U^2(D(p))=D(G(p))$. The machine $U$ has a one-tick ranking
and converges on every positive input.

Interpret bits as coefficients in $\mathbb F_2[X]$. Start $G$ at
$2^{2m}+2^m y+2^{m-s}$, $1\le s\le m$. After $m-s$ halvings the
polynomial is $1+X^s(X^m+y)$. Each of the next $s$ inputs is odd,
and the Gray operation adds the polynomial shifted right by one.
The result is $1+(1+X)^s(X^m+y)$. XOR away the known image at $y=0$.
Positions $s$ through $s+m-1$ of $(1+X)^s y$ are triangular in the
opposite direction, since the leading coefficient is one. Reversing
the indexing in Section 3 now gives **$m$ destinations per bit**.
Thus under the same hypothesis $G^m$ on $2m+1$ bits and $U^{2m}$ on
$4m+1$ bits would need $\Omega(m\sqrt{\log m})$ gates. This stronger
lower estimate does not order the actual complexities of the two maps.

There is even an exact shift construction here. Take $m=2r$ a power
of two, an $r$-bit payload and $1\le s\le r$. Reverse all $m$ bits of
the first product. The result is $X^{r-s}(1+X)^s\operatorname{rev}_r(y)$.
A second copy with parameter $m-s$, keeping its low $m$ bits, cancels
the factor because $(1+X)^m=1+X^m$. Only the shifted reversed payload
remains. This cancellation uses polynomial arithmetic without carries.

## Checks and scope

Run `python3 -B paper/check-iterate-routing.py`. It checks 2,464
Collatz examples with $8\le m\le16$, 1,538 packed-machine examples
through $m=7$, and 2,122 exact two-copy shifts. It checks every
monomial column for payload widths up to seven in those families.
These finite checks cannot verify the external asymptotic results.

[Stérin and Woods](https://mural.maynoothuniversity.ie/id/eprint/15714/1/DW_the%20collatz.pdf)
study restricted prediction problems and constant-depth circuits. The
present question concerns total gates at arbitrary depth. A lower bound
on computing a trajectory is compatible with a short proof that all
trajectories terminate. This note makes no priority claim.
