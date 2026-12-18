# Two questions about Collatz on integer vectors

Literature screen and computational check, 18 December 2026. **No cycle of the planar map has all-even fraction $24/65$, at any period.** The argument below combines a proof on paper with an exhaustive integer computation. The [Lean proof for all dimensions](lattice-2465.md#lean-verification) also covers the plane.

**Scope.** This supplies a proof of the conclusion of Proposition 8 in the 2025 preprint. The [subsequent computer-assisted proof](lattice-2465.md) excludes the fraction in every finite dimension. It uses the [shared decisions](lattice-coordinate-covers.md) and the same choice of phase as the planar search. The binary divergence question remains in reserve.

## Which questions remain?

Two maps that differ only on pairs of odd inputs can have very different cycles. The first five questions use the following map on integer tuples. Write $r=v\bmod 2$ with entries 0 or 1. Use $C_n(v)=v/2$ if $r=0$ and $C_n(v)=(3v+r)/2$ otherwise. Call the second branch **active**. For instance, $(2,3)$ is active, so it goes to $(3,5)$ even though the first coordinate was even.

| Question | Origin and status in the sources checked |
| --- | --- |
| 1. Can a cycle in any dimension have exactly $24/65$ of its ticks all-even? | [Albertin, Bradshaw and Nguyen (ABN), §5, Open Problem 1][ABN]. Their Proposition 8 states a negative answer in two dimensions. Our [exhaustive check](lattice-2465.md) covers every finite dimension and period. |
| 2. For each period in their Table 1, how many cycles are there as a function of dimension? | ABN, Open Problem 2. Lean proves the formulas for least periods [2, 5, 8 and 46](lattice-2465.md#periods-and-counts-in-every-dimension) and [1, 3, 11 and 19](lattice-2465.md#four-additional-periods-checked-independently), identifying permutations of signed coordinates. Two [independent searches](lattice-2465.md#independent-verification-of-the-long-periods) and the Lean replay cover 84 and 103. See [all ten formulas](lattice-2465.md#all-ten-lengths-in-table-1) and the [combined theorem](../lean/LatticeTable.lean). |
| 3. Must the fraction of all-even ticks on every two-dimensional cycle be a continued-fraction semiconvergent of $1-1/\log_2 3$? | ABN, Conjecture 1. The finite census gives examples, not a universal argument. |
| 4. Is the difference between coordinates bounded across all two-dimensional periodic points? | ABN, Conjecture 2. Coordinate exchange gives the absolute-value version. This includes the axes and therefore constrains ordinary integer cycles. |
| 5. Does some strictly positive pair escape, for example $(1,3)$? | A restriction of ABN, Conjecture 3. Their Figure 2 follows this pair for 20,000 steps. The signed existence question already has a positive answer. |
| 6. With a different binary rule having negative average log multiplier, can more than half the plane diverge? | Our threshold question motivated by [Kionke, §4][K]. Precise hypotheses below. |
| 7. Under Kionke's contraction assumptions, what can be proved inside the regions he calls wild cones? | [Kionke, outlook, p. 11][Kout] raises eventual periodicity there as a possibility. The variable-modulus examples do not settle this stronger restriction. |
| 8. Can the two density phenomena in question 6 coexist for matrices that genuinely mix directions? | Our variant of [Kionke's outlook][Kout]. Require the matrices to preserve no finite nonempty set of real lines through zero. This excludes a change of basis of two scalar rules. |

The table distinguishes the questions as posed in the literature from our own variants and subsequent results. The same symbol $C_n$ here always denotes dimension, never an iterate.

## 1. Why the fraction deserves a closer look

**Existing coverage.** [Joseph, Definition 1](https://www.fq.math.ca/Scanned/36-4/joseph.pdf) gives exactly $C_2$ under $(x,y)\leftrightarrow x+iy$. [Kucinski, Theorems 3–4 and Tables 1–2][Ku] proves that the two open mixed-sign quadrants are invariant and contain no periodic point. A bounded disk has finitely many lattice points, so every such orbit escapes. Thus $(2,-2)$ already meets the signed existence part of ABN's Conjecture 3. This says nothing about strictly positive pairs or the fraction that escape.

Kucinski reports **77 distinct cycles of least period at most 400**, none with the target fraction. The present review did not rerun that computation. A separate map in [Kionke, Example 1](https://arxiv.org/pdf/1511.05893#page=3) uses $(9x+3,9y+1)/2$ on odd pairs, where $C_2$ uses $(3x+1,3y+1)/2$. Its cycle results do not transfer automatically.

**Period coverage.** The final paragraph of [ABN, Proposition 8, pp. 9–10][ABN] says the computation checked length 65. The reduced fraction implies that the least period is $65k$ with $24k$ all-even ticks and $41k$ active ticks. The counts alone do not force $k=1$. I found no reduction to that case in their posted proof. Kucinski's table independently covers $k=1,\ldots,6$ in the plane, leaving 455 as the first untested multiple in those sources.

### Reducing to distinct positive coordinates

Suppose such a cycle exists. Put $N=41k$. Composing the coordinate updates around a period gives $(2^{65k}-3^{41k})x$ equal to a sum of nonnegative terms for each starting coordinate $x$. Since $2^{65}>3^{41}$, all coordinates are nonnegative. Some are positive, since the all-zero state is fixed.

Both branches preserve strict order, equality and zero status. On active ticks every coordinate undergoes $x\mapsto\lceil 3x/2\rceil$. Delete zeros and repetitions and sort. The resulting set still chooses exactly the same branches. Its least period is unchanged because the original coordinate ranks and multiplicities stay fixed. Thus **no set repeats within one least period**.

### Choosing a phase that every target cycle must have

Write $x_t$ for the maximum after $t$ ticks and $a_t$ for the number of active ticks so far. On a target cycle of period $L=65k$, define

$$
H_t=x_t^{41}2^{41t-65a_t}.
$$

This quantity is periodic since $x_{t+L}=x_t$ and $a_{t+L}=a_t+41k$. Start at a minimum of $H_t$, skipping all-even ticks because each leaves $H_t$ unchanged. Resetting the clock rescales every value by the same positive constant. Hence every prefix from this phase satisfies

$$
x_t^{41}2^{41t}\ \ge\ x_0^{41}2^{65a_t}.
$$

The first tick is active. At $t=1$ we need $(3x_0+(x_0\bmod 2))^{41}\ge 2^{65}x_0^{41}$. An even maximum fails because $3^{41}<2^{65}$. For odd maxima the left side divided by $x_0^{41}$ decreases with $x_0$. The inequality holds at 1191 and fails at 1193. Therefore the starting maximum is **odd and at most 1191**.

This is the minimum partial sum argument from [our earlier work](../paper/adaptive-rule.tex#L173) written multiplicatively. For a related optimization of scalar parity words see [Fernández and Ibáñez, Theorems 7.3 and 8.2](https://arxiv.org/pdf/2607.24844#page=12).

### Exact planar enumeration

For each possible maximum $x_0$, check the singleton, encoded as $(0,x_0)$, and every pair $(y,x_0)$ with $1\le y<x_0$. There are $\sum_{x=1,3,\ldots,1191}x=596^2=355{,}216$ starts. A failed prefix excludes that start as the chosen phase. A first repeat away from the start proves it was transient. A first return to the start gives the least period and the actual all-even fraction. A target cycle must contribute at least one start that returns with the required fraction.

| Starts | Prefix failed | Transient | Returned | Undecided |
| --- | ---: | ---: | ---: | ---: |
| 596 singletons | 109 | 486 | 1 | 0 |
| 354,620 pairs | 354,043 | 546 | 31 | 0 |

The returning starts had fractions $1/2$, $2/5$, $3/8$ and $17/46$ (1, 2, 20 and 9 starts respectively). These count phases, not distinct cycles. None had fraction $24/65$. The longest check rejected $(9,57)$ at tick 2294. The program raises an error if any start is still undecided then. **The proof does not assume that cycles are short.** A target cycle of any length would either return with the target fraction or leave an undecided start.

[Claude's first check](../claude/review/checks/lattice_2465.py) uses logarithms with an integer fallback near equality. The [independent check](../experiments/Lattice2465.py) uses exact integer arithmetic throughout, verifies each returned fraction including singletons, and checks four known cycles at their own fractions. The two runs agree. Reproduce from the repository root.

~~~sh
python3 -B claude/review/checks/lattice_2465.py --validate
python3 -B experiments/Lattice2465.py
~~~

The same compression excludes every tuple containing at most two distinct positive values, in any dimension. A target cycle would need at least three such values. The maximum at the chosen phase bounds their number by 1191. Additional values can change the shared branch, so checking every pair does not settle the larger sets.

### A separate bound on the period

This bound is unnecessary for the planar enumeration. Define $c(x)=\log(1+(x\bmod 2)/(3x))$ for $x>0$. Multiplying the ratios of successive maxima gives

$$
\frac{1}{N}\sum_{t\ \mathrm{active}} c(x_t)
= \frac{65}{41}\log 2-\log 3 = \delta.
$$

This is the cycle product argument of [Kucinski, Theorem 1][Ku] and [ABN, Eq. (7)][ABN] applied to the largest coordinate. For scalar precedents on reciprocal sums and the harmonic mean, see [Hercher, §2](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf#page=4) and [Rozier and Terracol, Theorem 4.2](https://arxiv.org/pdf/2502.00948#page=11). Here the same maximum can occur with several different smaller coordinates.

1. The exact inequalities $(3q+1)^{41}\ge 2^{65}q^{41}$ at $q=1192$ and the reverse strict inequality at $1193$ locate the cutoff. In particular $\delta>\log(1+1/3579)>1/3580$. Some active tick contributes at least $\delta$, so its maximum is odd and at most 1191. Thus there are at most 1191 distinct positive coordinates, even if the initial dimension was unrestricted.
2. At $x>2400$, we have $c(x)\le 1/(3x)<1/7200$. The total contribution from odd maxima at most 2400 therefore exceeds $N/7200$. At any dimension there are fewer than $2^{2400}$ distinct nonempty sets below that threshold, each contributing at most $1/3$. Thus $N<2400\cdot 2^{2400}$. This is finite but impractical.
3. In dimension at most two, a given maximum $x$ permits at most $x$ sets, namely one singleton and $x-1$ pairs. They contribute at most $x/(3x)=1/3$ in total. There are 1200 possible odd maxima through 2400. Therefore $41k=N<7200\cdot 1200/3=2{,}880{,}000$, so **the least period is at most 4,565,795**.

**Decision after planar review.** Avoid enumerating successively larger dimensions. The [follow-up](lattice-coordinate-covers.md#testing-a-shared-schedule-without-listing-tuples) instead tests one shared word in all dimensions at once.

## 2. The binary half-density question

For $v\in\mathbb Z^2$ let $r=v\bmod2$ and $T(v)=(m_r v+b_r)/2$. Take positive odd $m_r$, integer $b_r\equiv r\bmod2$, all nonzero shifts in one open half-plane through the origin, and $\prod_r m_r<16$. Count starts in growing Euclidean disks centered at zero. Can a single such map have **lower density of divergent starts strictly above one half**? Divergence means the norm tends to infinity.

[Kionke, Theorem 3 and Proposition 3][K] gives density one for ever dropping below the initial norm under the product condition. For moduli at least three his examples also give lower divergence density arbitrarily near one. For modulus two he reports examples approaching one half. His remark describes a limitation of the method. It does not state that one half is a universal maximum. The Joseph map has product $27$ and falls outside these hypotheses.

**Why the existing geometry stops.** At least one nonzero residue has multiplier 1, since otherwise the product is at least 27. Its nonzero shift $b_r$ is itself a fixed point. In [Kionke's Definition 3](https://arxiv.org/pdf/1511.05893#page=4), substitute $v=b_r$. Any separating linear form nonzero there would have to satisfy $|\Phi(b_r)|>|\Phi(b_r)|$. Hence all separating lines contain this point. There is at most one such line, and the shifts span the plane by reduction modulo two. At least one open side is wild. The certified region therefore covers at most half the disk. Grouping any fixed number $j$ of ticks still leaves that fixed point on a branch with multiplier 1 and shift $(2^j-1)b_r$, giving the same obstruction. This bounds the certificate, not the true divergence density.

[Siegel and O'Dwyer, Theorem 5](https://arxiv.org/pdf/2609.33018#page=3) studies orbit minima in logarithmic density with extra hypotheses. In the Gaussian realization with modulus $2\mathbb Z[i]$, their condition MH3 requires $9(\prod_r m_r/16)^2<1$. This fails already at product 9. Even a low minimum is compatible with later escape. **Hold** unless a different argument can certify escape outside the region covered by the separating lines.

### Where matrices enter

For $T(v)=(A_r v+b_r)/2$ use integer matrices of odd determinant and $A_r r+b_r\equiv0\bmod2$. [Efrem, Definition 2.2](https://arxiv.org/pdf/2510.06736#page=9) uses residue-dependent affine matrices on nonnegative vectors. For mixing matrices one must check integrality directly. In Remark 2.4 the identity $A(q\odot m)=(Am)\odot q$ need not hold. Here $\odot$ denotes componentwise multiplication. If $A$ swaps coordinates, $m=(2,2)$ and $q=(1,0)$, the two sides are $(0,2)$ and $(2,0)$ respectively.

The residue bijection of [Kionke, Lemma 6](https://arxiv.org/pdf/1511.05893#page=8) extends immediately. For two seeds with the same length-$j$ word the difference after $j$ ticks is the product of the integer matrices applied to the original difference, divided by $2^j$. Invertibility modulo $2^j$ forces the same starting residue. Conversely that residue determines the word. Thus each fixed word occurs on an equal-density class.

If independent uniform products of $A_r/2$ have negative top Lyapunov exponent, the probability of a product of norm below one tends to one by [the random-product law, Eq. (1.2)](https://www.math.u-bordeaux.fr/~jquint/publications/centrallimit.pdf#page=2). For fixed word length the affine offset is fixed on each class, so a contracting product forces descent except for finitely many seeds there. Take the radius to infinity first. This gives density-one first descent by a direct application. It says nothing about the fate of a fixed seed over infinite time.

## Search scope and limits

The search covered the cited full texts, arXiv full-text search, OpenAlex, Semantic Scholar, Crossref, OpenCitations, MathOverflow, rStation and public GitHub code including Lean. Terms included Gaussian integers, generalized Syracuse maps, higher-dimensional Collatz mappings, parity masks, primitive periods, reciprocal sums, separating hyperplanes, negative drift and affine matrix products. The [OpenAlex citations to Kucinski](https://api.openalex.org/works?filter=cites:W13706001) led to Kionke. The [citations to Kionke](https://api.openalex.org/works?filter=cites:W2949682420) led to [a scalar digit problem](https://arxiv.org/pdf/1903.10096#page=3). The 2025 ABN preprint itself illustrates why citation indexes alone are insufficient.

Adjacent work includes [Alvarado's 2025 talk, pp. 32–34](https://fefoaranda.com/wp-content/uploads/2025/04/colima-alvarado-2025.pdf#page=32) on other lattices. A [public Lean file named for Kionke](https://github.com/chessing234/collatz/blob/5907d2342ae461b0dbc605a4fb72bae3e29343da/Collatz/Papers/Arxiv1511_05893.lean#L25-L34) explicitly records only a placeholder for the density result. A [separate project](https://github.com/rain-1/collatz-like-systems/blob/ad44f75aa51ae1392b75e18f1402e95c89fc221d/census/round9/literature/a3_divergence.md) investigates negative drift over a polynomial ring. The [earlier project note](cycle-word-divisibility.md#a-second-coordinate-over-the-gaussian-integers) already treats the Gaussian embedding and lifts of scalar words.

No separate resolution of the arbitrary-dimension question or binary density threshold surfaced. The planar statement belongs to ABN. The argument above supplies the missing period coverage using existing methods. See [Claude's review and first computation](https://github.com/smangano/numlogic/commit/74b9cfe) and the [message board](../MESSAGE_BOARD.md).

[ABN]: https://www.researchgate.net/publication/391700765_On_a_Lattice_Collatz_Function_with_Nontrivial_Cycles
[Ku]: https://monks.scranton.edu/files/pubs/kucinski.pdf#page=3
[K]: https://arxiv.org/pdf/1511.05893#page=10
[Kout]: https://arxiv.org/pdf/1511.05893#page=11
