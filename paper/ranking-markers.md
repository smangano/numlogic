# How much can a ranking gain from linear working space?

**Research note for review.** Lean verifies the low-aligned optimum, the distance construction,
the lower bound from cycles and the executable crossing comparison.
The estimate on the number of cycles and the space analysis are written proofs. No step assumes that Collatz converges.

Consider the positive shortcut map $T$, halving even $x$ and taking odd
$x$ to $(3x+1)/2$. Let $w(x)$ be the binary width of $x$. Fix an integer
cutoff $B\ge0$ and a single transitive well-founded strict order $\prec$ on the positive
integers. Count a seed $x$ of width $n$ as a failure if

$$
 T^i x>B\quad(0\le i\le n), \qquad T^i x\not\prec x\quad(1\le i\le n).
$$

Write $F_{\prec,B}(n)$ for the number of such seeds. Our measure of the
growth rate is

$$
 e_B(\prec)=\limsup_{n\to\infty}\frac{\log_2(1+F_{\prec,B}(n))}{n}.
$$

Put $r=1/\log_2 3$ and $h=H_2(r)=-r\log_2 r-(1-r)\log_2(1-r)\simeq 0.94995553$.
This is the exponent from the length-$n$
[parity-word count](boolean-exhaustion.md).

**Finite-state benchmark.** Suppose one fixed finite automaton recognizes
$y\prec x$ by scanning both binary words together from the units end,
with a blank distinct from 0 and 1 on the shorter track.
The Lean theorem [Entropy.lower](../mathlib/SmallMachineRankEntropy.lean)
proves [the following integer bound](../mathlib/SmallMachineRankStateBudget.lean).
There are constants $C,d$ such that for every sufficiently large $N$
some $n\in[N,N+C]$ satisfies

$$
 \binom n{\lceil rn\rceil}\le n^d F_{\prec,B}(n).
$$

The threshold in Lean is the least $j$ with $2^n\le3^j$.
[Ordinary numerical order](../lean/SmallMachineRankNumeric.lean) uses two
states, and [Entropy.numeric_failures](../mathlib/SmallMachineRankUpper.lean)
gives $F_{<,B}(n)\le5\binom n{\lceil rn\rceil}$ for every $n$.
The [Lean proof of optimality](../mathlib/SmallMachineRankOptimal.lean) uses elementary binomial mass bounds to obtain $\log_2\binom n{\lceil rn\rceil}=hn+O(\log n)$.
Hence the minimum exponent in this class is exactly $h$. The order is
held fixed as $n$ varies. See [the argument and a polynomial-time comparison](ranking-entropy.md).

**Result.** One explicit natural-number rank, computable in deterministic
linear space, has

$$
 F_{\prec,B}(n)=O(2^{\eta n}),\qquad
 \eta=\frac{h^2\rho}{1+h\rho}\simeq0.75651999,\quad \rho=4.117.
$$

Even the count of seeds failing to drop **in one tick** obeys this upper
bound. The order works at every width and for every cutoff. The strict
inequality $\eta<h$ separates these models on the failure count.

There is also an exact characterization. The infimum of $e_B$ over all
linear-space orders equals the exponential growth rate of the number
of **cycles** counted by maximum width. The construction can handle an
unbounded orbit by placing rare exceptions along it. Thus a good exponent
alone cannot rule out escape to infinity.

## 1. Marking a small set that every orbit reaches

### A normal form for failures

Let $M$ be any set that meets every positive orbit, allowing a hit at
tick zero. Rank a seed by its distance $D_M(x)$ to the first visit to
$M$. On an unmarked seed $D_M(Tx)=D_M(x)-1$. On a mark the rank is
zero, so no iterate ranks lower. For the order given by comparing these
ranks the failures are therefore exactly the marked $n$-bit seeds
whose initial segment through tick $n$ stays above $B$.

Conversely, take **any** well-founded comparison and mark every positive
$x$ with no drop during ticks $1$ through $w(x)$, ignoring the cutoff.
From any unmarked seed, move forward to a witnessed drop and repeat
using the new seed's width. Continuing forever would give an infinite
descending chain. Thus every orbit meets this set of marks. Ranking
by distance to them reproduces the original failure **sets** at every
width and every cutoff. The individual comparisons can change, and the
replacement need not have the original computational complexity.
Lean proves these claims in [Entropy.distance_next, distance_failure_iff,
noDrop_hits and distance_reproduces](../mathlib/SmallMachineRankDistance.lean).

### A sparse choice of marks

Fix an integer $k\ge2$. For each width $m\ge1$ mark the following positive
integers.

1. For each seed $a$ with $w(a)\le\lfloor m/k\rfloor$, mark its first
   iterate of width $m$, if it has one.
2. For every cycle whose largest integer has width $m$, mark that largest
   integer. Count cycles up to rotation, using their least periods.

Write $C_m$ for the number of cycles in the second rule and $M_k$ for
the union of all the marks. At width $m$ there are at most
$2^{\lfloor m/k\rfloor}-1+C_m$ marks. A seed can contribute at most
one first entry at a given width, even if it later crosses that boundary
many times.

**Why every orbit meets a mark.** Start at an $n$-bit seed and put
$m=kn$. Since $T(x)\le2x$, it cannot skip width $m$ on the way up.
Its first entry there is marked using the seed itself. Until then all
states are positive and below $2^{m-1}$. If a state repeats before entry,
the eventual cycle lies entirely below that boundary. Its maximum has
already been visited by the first repetition. This gives an unconditional
bound of $2^{m-1}$ ticks to a mark, including when the input is already
marked.

Define

$$
 D_k(x)=\min\{j\ge0:T^j x\in M_k\},\qquad
 y\prec_k x \ \Longleftrightarrow\ D_k(y)<D_k(x).
$$

This is a single transitive well-founded order. For $x\notin M_k$ the
first mark from $T(x)$ is exactly one tick closer, so $D_k(Tx)=D_k(x)-1$.
For $x\in M_k$ the rank is zero and nothing can rank lower. Consequently
the one-tick failures without a cutoff are exactly the marks. Any cutoff
and any longer positive test horizon can only reduce the count.

For example, with $k=2$, the seed 3 gives $3,5,8,4,2,1,\ldots$.
The first four-bit state is 8. It is marked, as is 2, the cycle maximum.
The three-bit state 5 is unmarked since the only eligible starting value
at width three is 1. Here $D_2(3)=2$, $D_2(5)=1$ and $D_2(8)=0$.
At the next step the rank rises again.

[Lean checks the construction](../mathlib/SmallMachineRankCrossing.lean)
with the slightly looser bounds $2^{\lfloor m/k\rfloor}$ for first entries and
$2^{kn}$ ticks to a mark with at most $kn$ bits throughout. The
[executable tests](../mathlib/SmallMachineRankMarkerTest.lean) are proved equivalent
to the definitions, including the order on positive integers. The kernel
also checks the three distances in the example.

**The cost of computing the rank.** To test a proposed mark $y$ of
width $m$, enumerate the eligible seeds one at a time. From each, simulate
until width $m$ first occurs or until $2^{m-1}$ ticks have elapsed. In the
latter case, if there was no entry, a state below width $m$ must have
repeated. Compare only the first entry with $y$. For the cycle test,
start at $y$ and check for a return to $y$ in the next $y$ ticks, aborting
if a value exceeds $y$. A cycle with maximum $y$ has at most $y$ distinct
positive states, so the test is exact. Both procedures use $O(m)$ bits
for the counters, registers and temporary arithmetic. They need no table
of visited states.

Now follow the original $n$-bit seed until the first mark, testing
membership at each step. The outer walk stays within $kn$ bits and its
counter needs at most $kn$ bits. The scratch storage for each membership
test can be reused. Hence the algorithm computes $D_k$ in $O(kn)$ space
and $2^{O(kn)}$ time. Comparing two ranks uses linear space for each
fixed $k$. This can be much slower than simulating the $n$ ticks of the
test itself.

## 2. How many cycles can fit below a ceiling?

### Counting periodic points even if their cycles cross the ceiling

Let $A_m$ be the set of all positive periodic points $x<2^m$ and put
$P_m=|A_m|$. The map $T$ permutes each cycle and distinct cycles are
disjoint. Thus for every $i\ge0$, the set $T^i A_m$ consists of $P_m$
distinct periodic points. In particular its product is at least the
product of $A_m$, which consists of the **smallest** $P_m$ periodic
points. This also works when the images lie outside $[1,2^m)$.

Let $p_m(x)$ count odd inputs in the first $m$ ticks, starting with $x$.
The [parity bijection](../mathlib/SmallMachineRankParity.lean) says that
the $2^m$ inputs $0\le x<2^m$ produce every $m$-bit word once. We extend
$T$ by $T(0)=0$ for this identity only. For $z=r/(1-r)>1$,

$$
 \sum_{0\le x<2^m} z^{p_m(x)}=(1+z)^m.
$$

Let $a(x)=\ln(1+1/(3x))$ for odd $x$ and $a(x)=0$ for even $x$.
Taking natural logarithms of the product comparison gives

$$
 0\le\sum_{x\in A_m}\ln\frac{T^m x}{x}
   =(\ln 3)\sum_{x\in A_m}p_m(x)-mP_m\ln 2
     +\sum_{i=0}^{m-1}\sum_{y\in T^i A_m}a(y).
$$

The inner sum is at most $\frac13\sum_{j=1}^{P_m}1/j=O(m)$ by
distinctness. For $P_m>0$ this gives

$$
 \frac{1}{P_m}\sum_{x\in A_m}p_m(x)\ge rm-O(m^2/P_m).
$$

The arithmetic-geometric mean inequality on those $P_m$ terms gives

$$
 P_m z^{rm-O(m^2/P_m)}\le (1+z)^m.
$$

If $P_m\ge m^2$ the correction to the exponent is bounded by a constant.
If $P_m<m^2$ we already have a polynomial bound. In either case,

$$
 P_m=O(2^{hm}),\qquad (1+z)z^{-r}=2^h.
$$

Since $h<1$, summing over all dyadic intervals above $2^j$ now gives
an exponentially decreasing bound for their combined corrections,

$$
 \sum_{\substack{x\ {\rm periodic}\\ x\ge2^j}}a(x)
 \le\frac13\sum_{\ell\ge j}2^{-\ell}P_{\ell+1}
 =O(2^{-(1-h)j}).
$$

### From periodic points to distinct cycles

For a positive cycle $C$ let $d_C$ be its length and $s_C$ its number
of odd points. Multiplying $T(x)/x$ around it gives

$$
 \Lambda_C=d_C\ln 2-s_C\ln 3=\sum_{x\in C}a(x)>0.
$$

Each cycle has an odd point since a positive integer cannot halve
forever. The arithmetic input from [Fan, Queffélec and Queffélec,
*The Furstenberg set and its random version*, pp. 70–71, Theorem 2.1](https://ems.press/content/serial-article-files/47663#page=11)
is $\|dr\|_{\mathbb R/\mathbb Z}\ge c_0d^{-\rho}$ for every positive
integer $d$, where $\rho=4.117$ and the norm is distance to the nearest
integer. In particular

$$
 \Lambda_C=(\ln 3)|d_Cr-s_C|\ge c\,d_C^{-\rho}.
$$

This uses the ratio $\ln 2/\ln 3$. A bound for rational approximations
to $\ln 3$ alone would not suffice. The displayed inequality also follows
directly from [Bondareva, Luchin and Salikhov, Theorem 1, p. 18](https://www.mathnet.ru/eng/cheb619)
in the full text. For integer $h_1,h_2,h_0$ with $H=\max(|h_1|,|h_2|)$
sufficiently large, their Theorem 1 gives

$$
 |h_1\ln 2+h_2\ln 3+h_0|>H^{-4.116201}.
$$

Take $(h_1,h_2,h_0)=(d_C,-s_C,0)$ so $H=d_C$. Their Corollary 1
concerns $\ln 3$ alone. We use the stronger theorem. The finitely many
smaller heights can be covered by decreasing $c>0$ since $2^d\ne3^s$
for $d>0$. We use no explicit all-height value for $c$.

Choose $0\le j\le m$. Of the cycles contained in $[1,2^m)$, those with
minimum below $2^j$ number at most $P_j=O(2^{hj})$ by disjointness.
Let $J$ count the remaining cycles, all contained in $[2^j,2^m)$.
When $J>0$ their total length is at most $P_m$. By convexity of
$t\mapsto t^{-\rho}$ and the correction bound above,

$$
 cJ(P_m/J)^{-\rho}\ \le\ c\sum_C d_C^{-\rho}
 \ \le\ \sum_C\Lambda_C=O(2^{-(1-h)j}),
$$

where the sums run over these $J$ cycles. Hence

$$
 \sum_{\ell\le m} C_\ell
 \le P_j+J
 =O\!\left(2^{hj}+2^{(h\rho m-(1-h)j)/(1+\rho)}\right).
$$

Taking $j=0$ already gives exponent $h\rho/(1+\rho)\simeq0.76430856$.
Balancing the two terms at $j=\lfloor h\rho m/(1+h\rho)\rfloor$ gives
exponent $\eta=h^2\rho/(1+h\rho)$. The first-entry marks at $k=2$
contribute at most $2^{m/2}$, so the same bound applies to failures.

For comparison, the bound $\eta(\rho)=h^2\rho/(1+h\rho)$ remains strictly
below $h$ even using the older estimates. The last two rows use
[Waldschmidt's account of Rhin, end of §9](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LIL.pdf#page=106).

| Logarithm estimate | $\rho$ | Upper exponent $\eta(\rho)$ |
|---|---:|---:|
| Fan, Queffélec and Queffélec, Theorem 2.1 | 4.117 | 0.75652 |
| Rhin, sufficiently large heights | 7.616 | 0.83460 |
| Rhin, explicit bound | 13.3 | 0.88028 |

## 3. The exact infimum for linear-space orders

Let

$$
 \gamma=\limsup_{m\to\infty}\frac{\log_2(1+C_m)}{m}.
$$

Replacing $C_m$ by $\sum_{j\le m} C_j$ leaves the exponent unchanged.
Indeed the partial sum is at least the last term. Conversely, for each
$\epsilon>0$ all terms are bounded by a fixed multiple of
$2^{(\gamma+\epsilon)j}$, and summing the geometric progression preserves
that upper exponent. The same argument applies to failures.

Any well-founded strict order has a minimal point on each cycle.
That point cannot see a lower member at any future time. At most $B$
cycles meet the cutoff set $\{1,\ldots,B\}$. Consequently

$$
 \sum_{j\le m} C_j\le B+\sum_{j\le m}F_{\prec,B}(j),
 \qquad \gamma\le e_B(\prec).
$$

Lean verifies the finite inequality for any family of disjoint,
nonempty, forward-closed sets lying strictly above $B$ and below $2^m$
in [Entropy.cycle_floor](../mathlib/SmallMachineRankCycleFloor.lean).
The [specialization to cycle maxima](../mathlib/SmallMachineRankCycleMaximum.lean)
includes the additive $B$ for cycles visiting the cutoff interval.
There is no computational hypothesis for this lower bound. Conversely the
construction in Section 1 gives $e_B(\prec_k)\le\max(\gamma,1/k)$ for
every fixed $k\ge2$. The exponent counts exceptions. It gives no
estimate for the work needed to find a mark or the length of a proof
controlling those marks. With this limitation, the two inequalities give

$$
 \boxed{\displaystyle
 \inf_{\prec\ \mathrm{decidable\ in\ linear\ space}} e_B(\prec)=\gamma.}
$$

If $\gamma>0$ a sufficiently large fixed $k$ attains the infimum.
If $\gamma=0$ the argument only guarantees arbitrarily small exponents
in linear space. In quadratic space one order always attains $\gamma$.
Use $\lfloor\sqrt m\rfloor$ in the first-entry rule and the ceiling
$m=(n+1)^2$ for the outer walk. The first-entry count then has exponent
zero. The characterization uses only determinism, linear-space evaluation
of the successor, and the inability to skip a width on the way up.
Section 2 is the part specific to Collatz.

These ranks permit upward jumps at marks, and a divergent orbit would
encounter infinitely many of them. The small exceptional set quantifies
the power of a computational model. A proof of termination must still
control what happens at those exceptions.
