# Eighteen cycles force the proposed pair prices to be constant

26 December 2026 · [Proposal](1494-alternatives.md) · [Exact replay](../experiments/SmallMachine1494CyclePrices.py) · [Lean proof of the unbounded lengths](../lean/SmallMachine1494LateColumns.lean)

**Result.** For 1494, assume a score never increases under a single column step on every actual orbit, starting any fixed number of columns after the input. If it uses the previous and current letter, arbitrary ordered pairs of such labels, and a choice of coefficients by the last non-A letter, it is constant on all nonempty normalized complete columns. This holds for arbitrary signed real coefficients. It cannot even distinguish a six-letter column from an arbitrarily long one.

The pair obstruction arises from cycles alone, before attempting any auxiliary potential or sampling long climbs. The [earlier two-word obstruction](1494-prices.md) was for a different task, strict descent on a particular 21-column comparison. The current result concerns weak nonincrease on **every** column step. It does not decide whether every orbit of 1494 eventually repeats.

The [next three experiments](1494-cycle-search.md) use these cycle equations to search for a nonconstant score.

## Why the cycles matter

A score that never increases around a cycle must assign every point of that cycle the same value. Take the following complete column cycle from the input 11.

```text
CACAAA → BAAAAA → CBBBBBA → CACAAA
```

The first word ends in a C if we ignore As, while the other two end in B. One has seven letters and the others six. The equations already tie different lengths and both choices of coefficients together. In general, different cycles could have different values. Here 18 cycles impose enough independent equations to force one value even **between** cycles and on words outside all those cycles.

## The precise test

Start at the complete column after consuming the input bits, including the new A at the end. Strip leading As only after consuming those bits. At each further column, use the [word map](1494-alternatives.md#1-let-distant-letters-pay-for-each-other) $\Psi$ with cell bit zero, append A and strip leading As. Fix any $k\ge0$. Require $P(\Psi w)\le P(w)$ only on the words reached after **at least** $k$ further columns, for all positive integer inputs. The original domain $D=\Psi^2(R)$ includes all these words for $k=2$.

A complete nonempty normalized word starts in B or C, ends in A and contains neither BC nor CC by the [gap rule](../lean/SmallMachine1494Gap.lean). Prepend a marker #. Each position has a label consisting of its predecessor and itself. There are nine possibilities.

| Starts | Retained internal labels | Other internal labels |
|---|---|---|
| #B, #C | AA, AB, AC, BB, CB | BA, CA |

Write $n_i$ for the count of label $i$ and $N_{ij}$ for the number of position pairs in strictly increasing order with labels $i,j$. Adjacent and overlapping labels are allowed. Let $s$ be the last non-A letter of the word. The most general proposed price is

$$
P(w)=c_s+\sum_i a_{s,i} n_i+\sum_{i,j} b_{s,i,j} N_{ij}.
$$

An empty word gets its own value. The additive control omits the last sum. In particular length is already available as the sum of the singles.

## Why 74 numbers suffice

For one choice of $s$, the formula above has $1+9+81=91$ coefficients. Think of a label as a directed edge from its first character to its second. The word traces a path from # to A.

For $v=B,C$, let $e_v=v\mathrm A$ be its exit to A. The incoming edges excluding self-loops are $J_B=\{\#\mathrm B,\mathrm{AB},\mathrm{CB}\}$ and $J_C=\{\#\mathrm C,\mathrm{AC}\}$. These are the only ways to enter from outside $v$, and $e_v$ is the only way to leave. Let $[E]$ be one if $E$ holds and zero otherwise. Flow balance on the complete path, on the prefix before each $j$ and on the suffix after each $i$ gives

$$
\begin{aligned}
n_{e_v} &= \sum_{a\in J_v} n_a,\\
N_{e_v,j} &= \sum_{a\in J_v} N_{a,j} - [\operatorname{source}(j)=v]n_j,\\
N_{i,e_v} &= \sum_{a\in J_v} N_{i,a} + [\operatorname{target}(i)=v]n_i.
\end{aligned}
$$

For example, just before traversing an edge out of B there has been one more entry into B than exit. This accounts for the minus sign in the second line. Apply that line to eliminate BA and CA in the first position, then the third line to eliminate them in the second position. Apply the first line to any remaining singles of these two types.

A start label can never be second in a pair. Every other occurrence is preceded by exactly one start, so its count is the sum of its two pair counts with a start. The constant equals the sum of the two start indicators. This leaves

- two start indicators,
- ten pairs consisting of a start followed by one of the five retained internal labels,
- twenty-five ordered pairs of retained internal labels.

That gives 37 coordinates per selector, or 74 in total. Put zeros in the block for the unused selector. Call the resulting vector $V(w)$. Every proposed price is a dot product with $V(w)$. This reduction works on the whole language with the three elementary restrictions above, even when a word violates the longer gap conditions.

## Exact finite calculation

The [replay](../experiments/SmallMachine1494CyclePrices.py) takes the 18 positive seeds in [the existing period log](../claude/machines/cyc1494.txt). It verifies the integer periods, computes the actual complete column of each seed and iterates until the **whole trimmed word** repeats. The second return check is essential. An integer return alone need not identify its column. These are two cycles of length 3, fourteen of length 12 and two of length 18. All 210 words are distinct. No completeness claim about the census is needed.

Every one of these transitions occurs arbitrarily late on its own orbit. Thus $P$ must assign equal scores to its two endpoints for any fixed $k$. Stack the rows $V(w)-V(\Psi w)$ for these 210 words. Integer elimination with exact removal of common factors gives the following ranks over the rationals and hence over the reals.

| Test | Original coordinates | Original rank | Reduced coordinates | Reduced rank |
|---|---:|---:|---:|---:|
| Additive | 20 | 13 | 14 | 13 |
| Ordered pairs | 182 | 73 | 74 | 73 |

The reduced pair matrix therefore has a one-dimensional nullspace. A vector with ones on the four start indicators and zeros elsewhere belongs to it, since its value on every nonempty word is one. It spans the nullspace. Thus **every score satisfying even these cycle equations is constant** on the entire language just described. The empty word is unconstrained by those equations.

## Why waiting cannot fix this

For input $2^n$, let $w_{n,k}$ be the normalized complete column after the $n+1$ input bits and $k$ further zero cells. For every fixed $k$,

$$
\lim_{n\to\infty}|w_{n,k}|=\infty.
$$

The first $n$ ticks on $2^n$ apply the unshifted scanner $n$ times to 1 while consuming the low zeros. That unshifted orbit [escapes](../lean/SmallMachineCopyRaw.lean). By the [row identity](../lean/SmallMachine1494Psi.lean), $w_{n,k}$ represents the row just $k+2$ shifted ticks later. Each such tick loses at most two bits. A column of length $b$ represents a row of at most $2b$ bits. Together these facts give the limit. The [Lean module](../lean/SmallMachine1494LateColumns.lean) proves this and excludes a uniform finite bound on the nonempty columns.

Consequently no score in the test can dominate length, even up to a fixed additive allowance, after any fixed delay. The inputs vary in the limit. **No single input has been shown to escape.**

## A second obstruction at shrink checkpoints

We also tested the [other proposal](1494-alternatives.md#a-second-way-to-attack-all-climbs) on exactly the same 18 integer orbits. This time use the ordinary binary row $x$ just after its width has shrunk. Let $r(x)$ be the number of gains before the next shrink and $H(x)$ the row just after it. Width changes by $r-2$. The proposed reserve inequality is equivalent to a price $P(x)=\mathrm{width}(x)+E(x)$ that dominates width and satisfies $P(H(x))\le P(x)$.

Use a separate affine formula for each $r=0,1,2,3$. Read the bits of the positive integer from low to high through its highest one, without padding. Count edges labeled by scanner state **before** the bit, previous bit (or #), and current bit. Width is the sum of the counts. Allow signed weights, a free offset and a fee determined by the final reader state. Zero is separate.

**Short certificate.** The 18 integer cycles give 70 checkpoint comparisons, each necessarily an equality. For each of the four branches keep the offset indicator and ten transition counts, zeroing the other blocks. Call this 44-coordinate vector $U(x)$. The matrix with rows $U(x)-U(H(x))$ has rank 20. Appending $U(12)-U(6)$ leaves its rank exactly 20, so every admissible price satisfies $P(12)=P(6)$.

This one equality suffices. Write $S$ for the scanner before dropping the low bit. A low zero in the initial state emits zero and leaves the state unchanged, so $S(2x)=2S(x)$. Direct calculation gives $S(10)=6$ and $S(3)=1$. Therefore, for every $m\ge1$,

$$
10\cdot 2^m \xrightarrow{\text{shrink}} 3\cdot 2^m
\xrightarrow{\text{shrink}} 2^{m-1}.
$$

Thus the middle terms really are checkpoints and have $r=0$. In low-bit-first order they read as $0^m11$. Moving from 6 to 12 adds one internal edge $(\mathrm A,0,0)$ and nothing else. The same is true for every successive doubling of the middle terms. Hence $P(3\cdot 2^m)=P(6)$ for all $m\ge1$, contradicting the required lower bound $m+2$.

**What the other branches tell us.** There are five reachable reader states $(\mathrm A,\#),(\mathrm A,0),(\mathrm A,1),(\mathrm B,1),(\mathrm C,0)$ with two edges each. The last bit is one. The final state is $(\mathrm A,1)$ for a shrink on the next tick and $(\mathrm B,1)$ for a gain, by the [scanner table](../experiments/SmallMachine1494Pairs.py). Thus the terminal fee can be folded into the offset of each branch. At each vertex the outgoing count minus incoming count equals the indicator of the start minus the indicator of the final vertex, multiplied by the offset coordinate. Four of these five equations are independent because the underlying graph is connected. Consequently each branch spans at most $11-4=7$ dimensions.

Only $r=0,2,3$ occur among these cycles. Together their vectors span at most 21 dimensions. The differences have rank 20 and sum of offset coordinates zero. A single evaluation has sum one, so the differences span the entire subspace with sum zero inside that span. Thus every admissible score is constant across **all** positive rows of those three branches. The cycle calculation alone says nothing about the remaining branch $r=1$, which occurs at 1 in $5\to1\to3\to0$.

**Seven short paths settle the fourth branch.** Start at each of 196, 360, 492, 652, 680, 1288 and 1308. In each case the replay checks two shrinks followed by one gain and one shrink. Write $y,z,t$ for the three successive post-shrink rows. Then $r(y)=0$, $r(z)=1$ and $r(t)\in\{0,2,3\}$. For example 196 gives $196\to46\to13\to29\to5$ if read by this rule. Since $P(y)=P(t)$, nonincrease forces $P(z)$ to have the same value. Appending the seven rows $U(y)-U(z)$ raises the rank to 27. The four branches span at most 28 dimensions, so the same argument forces a single value for **all positive rows**. This last deduction uses nonincrease from the first post-shrink checkpoint, not just on cycles.

[Ben-Amram and Genaim, Definition 3.4 and Lemma 3.5](https://arxiv.org/pdf/1208.4041#page=12) use transitions and unbounded directions to exclude linear rankings in a different setting. Here an actual family of binary rows supplies the direction, and weak nonincrease forces equality around cycles. We use no assumption that the set of all row transitions is polyhedral.

## Scope and verification

The rank test is a useful preliminary check whenever a proposed price is linear in a finite list of observations. First ask how many degrees of freedom remain after all the known cycles receive equal values within each cycle. If only constants remain, no optimization of the coefficients can rescue a bound on unbounded sizes. Here the test settles the proposed pilot at its first stopping condition. We did not increase the context, run a solver or change the degree.

The result leaves open rules that exempt a proved terminal region, compare only at selected return times, or choose among scores by a more expressive operation. A maximum of scores need not make each individual score constant around a cycle. The shrink result concerns the given reader and all post-shrink checkpoints. A different choice of observations or a different return rule requires its own test.

[Colcombet, Douéneau-Tabot and Lopez, Example II.3 and Definition II.5](https://arxiv.org/pdf/2207.07450#page=2) describe counts of tuples of positions. [Karhumäki, Saarela and Zamboni, Lemma 2.3](https://arxiv.org/pdf/1301.5104#page=4) relate factor counts and endpoints. [Müller-Olm and Seidl, Lemma 7](https://www.uni-muenster.de/imperia/md/content/informatik/agmueller-olm/publications/icalp04.pdf#page=10) test identities via a linear span of lifted features. [Kiefer, §2, Algorithms 1–2](https://arxiv.org/pdf/2009.01217#page=3) computes a basis over a field for the forward space of a weighted automaton. These are precedents for the tools. Here a specific set of genuine cycles supplies enough independent equalities. We do not assume that these cycles span all reachable words as strings or that the method works on other machines.

From the repository root run

```sh
python3 -B experiments/SmallMachine1494CyclePrices.py
lake build --wfail SmallMachine1494LateColumns
lake env leanchecker SmallMachine1494LateColumns
```

The flow reduction is a written proof. The cycle returns and ranks are exact Python checks outside Lean. Lean verifies the separate unbounded-length argument.
