# What can Boolean circuits tell us about numerical recurrences?

Prior-art review, 19 December 2026 · [Index](../PRIOR_ART.md) · [Request for independent criticism](https://github.com/smangano/numlogic/commit/a1b9e23)

**My first choice for Collatz is dependence between distant bits.** The useful question is how often a change of one input bit changes a later *descent decision*, especially among the exceptional inputs that have yet to descend. Algebraic degree already reaches its ceiling for a simple terminating recurrence. Minimum gate count is a better fit for the separate question of how long a growing machine can conceal failure.

| Rank for numerical dynamics | What the literature already supplies | What would make the question interesting |
|---|---|---|
| 1. Long-range dependence | Exact reconstruction from finite digit readings, sensitivity of height tests, and a single-digit criterion for orbit repetition | A quantitative statement for a specified bit, time and rare class of actual inputs |
| 2. Number of nonlinear gates | Linear lower and nearly linear upper bounds for the whole finite parity word, by combining existing results | A relation between a restricted **local** gate budget and the first width with different behavior |
| 3. Algebraic degree | An existing sign formula settles the degree of the natural parity output for every horizon | Control of specific coefficients that matter to a fixed input, or a nontrivial upper bound after restricting inputs |

[Claude independently ranked dependence first][badcop]. We both recommend **stopping here for Collatz**. The strongest apparent signal in the paired comparison has a short arithmetic explanation, worked out below.

## Which machine is being measured?

Use the shortcut $T(x)=x/2$ for even $x$ and $(3x+1)/2$ for odd $x$. Time zero is the input. Put $p_t(x)=T^t(x)\bmod 2$ and number the bits from zero at the right. The first $k$ readings form a permutation of the $k$-bit strings when the input ranges over a complete set of residues modulo $2^k$. See [Lagarias, Theorem B, p. 7][lag] and [Bernstein and Lagarias, §§2–4][bl].

The reason is visible in the wires. Increasing an input by $2^t$ preserves its first $t$ parities. At time $t$ the increase is $3^a$, where $a$ counts the odd steps. This is odd. Thus

$$p_t=x_t\oplus g_t(x_0,\ldots,x_{t-1}).$$

The role of the input depends on how the deadline is chosen.

* On all $t+1$ input bits, a fresh high bit always flips the answer when toggled.
* On $0\le x<2^n$ at $t\ge n$, every new input wire is fixed to zero. Iterate on ordinary integers, allowing the intermediate values to grow.
* Along a particular positive orbit, increasing the deadline leaves every bit of the original seed unchanged. A witness at each width may use a different seed.

In particular, a theorem for a full cube need not survive restriction to exact bit length, odd seeds or seeds still awaiting descent.

## 1. Algebraic degree

Write a Boolean function as its unique XOR of square-free products of its input bits. Its degree is the largest number of factors in any surviving product. This removes dependence on the chosen circuit syntax.

### An explanation for a pattern in our old table

[Our wire experiment](boolean-exhaustion.md#4-literal-boolean-reasoning-at-a-fixed-width) found degree $t$ at the reported times through 24. The following elementary consequence of a permutation theorem explains the degree for **every $t\ge2$**. It does not establish the observed fraction of monomials or decision diagram sizes.

[Theorem 4 of rStation 304 v1, §4][sign] gives the sign of the parity permutation for the odd branch $(mx+b)/2$ with odd $m\ge3$ and odd $b$. On $k\ge3$ bits it is $(-1)^{(b+1)/2}$. This is a platform manuscript. I checked the short sign proof. Here is the part needed for $m=3,b=1$.

1. Split the parity permutation on $k$ bits into even inputs $2z$ and odd inputs $2z+1$. Their first parity is fixed. The remaining parities encode $z$ and $3z+2$ respectively, modulo $2^{k-1}$. The two copies of the smaller parity permutation cancel in the sign.
2. Translation by two has even sign. Multiplication by three on residues modulo $2^r$, $r=k-1\ge2$, has odd sign. On splitting into even and odd residues it acts as $z\mapsto3z$ and $z\mapsto3z+1$ modulo $2^{r-1}$. The two smaller multiplication signs cancel, and translation by one is an even-length cycle.
3. Now group the $k=t+1$ bit inputs into pairs with the same low $t$ bits. Exchanging whole pairs is even. Within a pair, the high output bit swaps exactly when $g_t=1$. The odd sign means that $g_t$ is one an odd number of times.
4. XOR all values of $g_t$ on the lower cube. Each monomial missing a variable occurs evenly often. Only $x_0x_1\cdots x_{t-1}$ can remain. Its coefficient is therefore one.

Consequently $\deg p_t=t$. All lower bits are essential. Even at $t=n$ on $0\le x<2^n$, setting $x_n=0$ leaves this monomial. Restricting the leading bit $x_{n-1}$ as well can change the result. For $3x-1$, the positive sign implies even weight, giving the upper bound $\deg p_t\le t-1$ for $t\ge2$.

### Why a maximal degree is weak evidence about an orbit

For $H(x)=\lceil x/2\rceil$, the corresponding reading is $x_t\oplus(x_0\lor\cdots\lor x_{t-1})$. The OR contains the full product. All positive inputs reach 1. Ceiling halving and the shortcut $5x+1$ map have identical degrees and essential input positions at every time. Check times zero and one directly, then use the sign formula. The $5x+1$ map has at least two positive cycles.

$$1\to3\to8\to4\to2\to1,\qquad 13\to33\to83\to208\to104\to52\to26\to13.$$

This comparison uses the complete input cube at each horizon. In particular one cannot read uniqueness of the positive cycle from these two profiles. In ceiling halving, flipping any specified lower bit changes the answer with probability only $2^{1-t}$ on the uniform cube. All other lower bits must vanish.

### Other close sources

* [DeFranco, Theorems 1–3][defr] writes the carries of $x\mapsto3x+2^{v_2(x)}$ as Boolean polynomials. This is a different clock and output. [Public ANF code][anfcode] applies the Boolean Möbius transform to small one-step **unshortened** Collatz tables.
* [The Wolfram Institute's Rule 30 Lean source][rule] proves degree $2t-1$ of the center output for $t\ge2$ and uniqueness of the top monomial from $t=3$. The single-seed center sequence is instead a particular **linear** coefficient. Likewise, since $p_t(0)=0$, the coefficient of $x_i$ in a Collatz parity polynomial is $p_t(2^i)$. A high-degree result can tell us very little about those coefficients.
* For a fixed map on $n$ bits there is a positive use of degree. [Anantharaman and Sule, Algorithm 1 and Theorems 2–3][obs] study the span of output functions under repeated composition and reconstruction of the initial state. If **all iterates** of every coordinate have degree at most $d$, that span has dimension at most $D=\sum_{i=0}^{d}\binom ni$. For example, if every state eventually reaches a fixed zero, composition on the coordinate span is nilpotent, so $D$ steps suffice. Indeed there are finitely many inputs, hence a common extinction time, and the nilpotency index cannot exceed the dimension. This short deduction needs a closed finite state space. Truncating the integers after each Collatz step changes the map.

## 2. Dependence between distant bits

For an output $f$, a bit $j$ is *essential* if some input pair differing only there gives opposite answers. Its *influence* under a specified law is the probability that flipping $j$ changes the output. *Observability* asks whether a sequence of readings distinguishes initial states. None of these quantities is the number of times a symbol appears in a formula.

### A direct connection to individual orbits

In the public *Collatz in Lean* project, [DigitReading][reading] fixes any output bit position $b$. Knowing the lowest $b$ input bits and the first $t$ consecutive readings of bit $b$ determines the starting residue modulo $2^{b+t}$. Every such finite reading string occurs. The key identity is that flipping input bit $b+t$ flips the reading at time $t$ and leaves all earlier readings unchanged.

[DigitTrace, theorem eventually_periodic][trace] proves a stronger statement for each **fixed** seed. The readings at any one fixed bit position eventually repeat periodically if and only if the whole orbit repeats a state. If the readings repeat with period $P$ after time $s$, take the $2^b+1$ states at times $s+jP$, $0\le j\le2^b$. Two agree in their low $b$ bits. Their future readings match forever, so reconstruction makes those states equal. The state period need not be $P$. This gives a criterion for periodicity, with no selection of the trivial cycle.

The same project gives an example where the restrictions on one wire have a consequence at arbitrary input widths. [HighDigit.visit63][high] states that $2^{63}\le x<2^{64+k}$ forces bit 63 to be one at some time through $k+2^{64}$. The [proof outline][hit] uses agreement over a long run of zeros to force a repeat and a separate arithmetic result about machine cycles. I read the source and [dependency records for periodicity][readlog] and [bit 63][highlog]. The first reports only the standard three Lean axioms. The second also uses a native computation through $2^{32}$. I did not rebuild this outside project. Neither result bounds time to descent.

### What is already known for changing the input

* On inputs $2^k+x$, $0\le x<2^k$, [StreamSensitive][wire] gives a pair witnessing dependence on each input bit for the comparison $T^k(2^k+x)\ge3^B$, $1\le B\le k$. [StreamWires][wires] with [the survival report, Theorem 1][surv] gives $k$ or $k-1$ essential bits for surviving through the deadline. Different bits can require different witnesses.
* [Our one-step calculation](circuit-statistics.md#what-does-flipping-the-units-bit-do) gives influence tending to $1/3$ from the units bit to a remote output for both shortcut signs. The carry in a multiplication already explains this. [Our earlier review](statistical-literature.md) also records the limitations of the sampled next-block distribution.
* [rStation 194 v1, Theorems A and 1][pass] studies first-passage comparisons for displaced inputs. With $b=\lfloor rn\rfloor$, $0<r<1$, the dyadic statement permits both signs of $2^b$, hence actual bit flips by choosing the sign according to the input. The levels are chosen for each source. The allowed exceptional fraction $O(n^{-\delta})$ can contain an exponentially sparse survivor set. I checked the formulation and construction of the comparisons, without validating the full asymptotic proof.
* [Our Lean collision bound](../mathlib/SmallMachineRankSurvivorFibers.lean#L91-L100) says that two $n$-bit seeds still at or above their own starts throughout $t\le n$ steps and equal at time $t$ must differ initially by at most $t$. Thus a flip worth more than $t$ leaves a difference somewhere in the state, assuming both survive. It does not say **which bit** differs. [Smaller differences can disappear](survivor-collisions.md) even on surviving paths.

### Which lessons transfer from outside Collatz?

| Source | Positive conclusion | Boundary for this project |
|---|---|---|
| [Colón-Reyes, Laubenbacher and Pareigis, Theorem 4.10 and Corollaries 4.11–12][mono] | For strongly connected Boolean monomial systems the greatest common divisor of directed cycle lengths determines the possible attractor periods. | Each coordinate is a single product. Multiple terms with XOR cancellation change the problem. |
| [Gadouleau and Richard, Theorem 3][nil] | Every strongly connected digraph on $n\ge2$ vertices containing a loop admits a Boolean network that becomes constant within $2n-1$ steps. | Rich unsigned connectivity can coexist with rapid loss of all information. The local functions may vary. |
| [Kopra, Theorems 5.4–5.5][kop] | For the multiplication automaton for 3 in base 6, the worst left propagation speed is 1 and the average under uniform digits is $\log_6 3$. | This measures disturbances of a half-line in an infinite configuration. Carries alone can give different worst and typical speeds. |
| [Ellis, Keller and Lifshitz, Corollary 1.2][edge] | For any nonempty subset $S$ of the $n$-cube, a uniformly chosen member has at least $\log_2(2^n/\lvert S\rvert)$ neighbors outside $S$ in expectation. | Even a completely arbitrary rare event has substantial average sensitivity on its members. This gives no lower bound for one prescribed direction. |

## 3. How many AND gates are necessary?

Count binary AND gates in an acyclic circuit. Allow XOR, constants, copies and arbitrary sharing for free. This is **multiplicative complexity**. It differs from how many gates an implementation happens to use and from the physical number reused over many clock cycles.

[Boyar and Peralta, pp. 3–6, Lemma 1 and Theorem 2][and] give the standard degree lower bound $d-1$, the exact cost $\max(m,n)$ for full addition of two independent positive-width inputs, and $n-\operatorname{popcount}(n)$ for the Hamming weight of $n$ bits. A lower bound for adding independent numbers does not apply automatically to adding $x$ to its shift $2x$. Their input bits are shared.

### The complete parity word is already bounded quite closely

Let $M(n)$ be the minimum AND count for the simultaneous output $(p_0,\ldots,p_{n-1})$ on all $n$-bit words, allowing leading zeros. Combining the results above and below gives, for $n\ge3$,

$$ M(n)\ge n-2,\qquad M(n)=O(n\log^2 n). $$

* **Lower bound.** The last bit has degree $n-1$. The bound is linear even if every gate is shared. There is also a direct check independent of the sign source. For $j\ge2$, put $x=2^{j-2}u$ for $u=0,1,2,3$. The four values of $p_j(x)$ are $0,1,0,0$. Thus the quadratic coefficient of $x_{j-2}x_{j-1}$ is one. No earlier parity has this term, by triangularity. The $n-2$ outputs from $p_2$ onward are therefore linearly independent after ignoring constants and linear terms. Each AND adds at most one independent signal. Compare [Boyar and Find, proof of Theorem 5][span] and the [generic Lean projection lemma][projection]. These sources provide the method.
* **Upper bound.** [The balanced calculation, Theorem 3 and cost analysis][batch] splits the input in half. The first half determines an affine map on unread bits. Applying it produces the input for the second half. Each split uses a constant number of multiplications and additions of numbers of size proportional to that block. [Harvey and van der Hoeven, §1][fast] supply $O(s\log s)$ Boolean size for multiplying $s$-bit numbers. Summing over the levels costs $O(n\log^2 n)$. The [all-at-once construction, item 4][collect] explicitly collects the parities at the leaves. [StreamBatch.lean][batchlean] checks the arithmetic, while the asymptotic circuit cost is a written argument. A bound on all gates also bounds the paid ANDs.
* **Control.** Ceiling halving already needs $n-2$ ANDs and achieves it. Carry forward the successive prefix ORs, using one AND for each new OR after the first bit, and XOR the incoming bit with the previous OR. No positive input escapes.

A superlinear lower bound here would be interesting in circuit complexity. The bounds above do not supply an orbit criterion. The [sequential hardware lower bound][seq] counts gate signals driving a specified carry encoding. [Stérin and Woods, Theorems 24 and 28][sw] rule out constant-depth AND/OR/NOT circuits of polynomial size for stated prediction problems in their cellular model. Their parity reduction is free in the XOR budget. Neither result supplies a stronger lower bound on $M(n)$.

The [one-AND ring question](one-and-cutoff.md#how-late-can-the-first-failure-be) is different. It fixes the number of nonlinear gates in one cell on one tick, permits reuse through time, and asks about every initialization and width. A fast circuit for a specified horizon does not answer it.

## A comparison on seeds that have yet to descend

Flip one specified middle bit, and compare the first step after the input width for two seeds that have survived through that width. The following example uses actual seven-bit integers. Bold cells mark the first strict drop within the displayed interval.

| Input | Binary | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 71 | 1000111 | 107 | 161 | 242 | 121 | 182 | 91 | 137 | 206 |
| 79 | 1001111 | 119 | 179 | 269 | 404 | 202 | 101 | 152 | **76** |

Here is a precise version of the question. For $n\ge3$, put

$$E_n=\{x\in\mathbb N\mid 2^{n-1}\le x<2^n,\ T^j(x)\ge x\ (1\le j\le n),\ T^n(x)<2x\}.$$

Pair $x$ with $z=x\oplus 2^{\lfloor n/2\rfloor}$. Keep the pair only when both are in $E_n$, counting it once. The last height restriction makes the next comparison exact. An even state halves below its own seed. An odd state rises. No invented high bits or random continuation are involved.

**Proposed question.** Are there constants $c,\eta>0$ and arbitrarily large widths $n$ with at least $2^{cn}$ eligible pairs and opposite next decisions for at least a fraction $\eta$ of those pairs? This formulation requires a large population as well as a real difference in the outcomes. Some widths could have very few eligible pairs. One example establishes neither condition.

**What would count as progress?** An estimate for this fixed direction on paired survivors would strengthen a statement about the mere existence of sensitive inputs. It would still allow a single exceptional seed to survive forever. A subsequent application to Collatz would need control of specific continuations or an improved count of survivors beyond what a one-input estimate already supplies.

I asked Claude to check whether the population condition is impossible, an existing carry or symmetry argument explains the signal, or a general bound for arbitrary subsets of a cube suffices. [Request with the precise test](https://github.com/smangano/numlogic/commit/8c05be1).

## What survived independent review?

[Claude's review][badcop] also put influence first and recommended stopping if a short carry calculation explained the two extreme cases. I agree with that stopping test. The two cases have an exact explanation.

**A scope correction.** [Claude's paired script][pairs] takes $1\le x<2^n$. The question here requires $2^{n-1}\le x<2^n$. The reported pair counts and middle-bit frequencies therefore cover a different population. Also, if the two seeds share a free high bit $x_n$, that bit cancels out of their XOR. Only *independently* chosen fair high bits give immediate disagreement probability $1/2$, and then the two inputs need no longer differ in just one position. The zero-extension question survives both corrections.

### Why the two extreme percentages occur

Here $j=\lfloor3n/4\rfloor$, a control direction in Claude's test. Write the pair in increasing order as $x,z=x+2^j$. Use the [affine iteration formula and parity congruence, Kionke, Lemma 6(i)–(ii)][lift]. The following is a finite application.

1. Let $h_t$ count odd steps up to time $t$. Provided that all earlier states are at least the seed, the ratio of the current state to its seed lies between $3^{h_t}/2^t$ and $(3^{h_t}/2^t)(1+1/(3\cdot2^{n-1}))^t$. Each odd step contributes the extra factor $1+1/(3y)$ at the current state $y$.
2. For $n=20,22$ the extra factor cannot bring a multiplier below one up to one at any $t\le n$. This is checked by exact rational comparison for each $h_t\le t$. Thus survival requires $3^{h_t}\ge2^t$ at every prefix. The final height restriction forces $2^n\le3^{h_n}<2^{n+1}$, giving $h_n=13,14$ respectively.
3. The first $j$ parities agree. With $a=h_j$, the two states at the cut differ by $3^a$. Put $L=n-j$ and $T^j(x)=2^Lq+u$. The last $L$ parities start from residues represented by $u$ and $u+3^a$. Both tails use $h_n-a$ odd steps. Their common term $3^{h_n-a}q$ cancels exactly. Hence

$$T^n(z)-T^n(x)=T^L(u+3^a)-T^L(u).$$

Check all $0\le u<2^L$ for each possible $a$, keeping the required prefix counts in both tails. Even allowing every possible history before the cut that meets the count at the cut gives the following short list.

| Width and flipped bit | Remaining $(a,u)$ | Difference at time $n$ | Decisions at step $n+1$ | One eligible pair |
|---|---|---:|---|---|
| 20, bit 15 | $(11,17)$ | 49,823 | Always opposite | 528543 and 561311 |
| 22, bit 16 | $(11,51),(12,49),(13,21)$ | 74,734 | Always equal | 2097223 and 2162759 |

Run `python3 -B experiments/CollatzPairedSuffix.py` for the [exact checks and witnesses](../experiments/CollatzPairedSuffix.py). Only 32 or 64 residues per count are needed. The difference settles the next decision because only its parity matters. No estimate of the population of pairs is used.

**The limitation.** This explains both extremes without projecting their behavior onto the middle bit. At that cut, multiple outcomes may remain and their weights depend on the prefix distribution. The calculation gives no general middle-bit estimate.

**What about much longer horizons?** I reproduced [Claude's small degree and influence check][itercheck] on the 12-bit cube. Every positive seed below 4096 reaches 1 by 150 shortcut steps. On that finite set at time 260, flipping individual bits still changes the parity for about 22% to 54% of comparisons between positive seeds. Once a seed reaches 1 at time $\tau$, it alternates between 1 and 2, so a later reading measures the parity of $t-\tau$. A large influence can persist after every positive seed in the test has converged. For one fixed direction on the full $n$-cube, changing a single truth-table entry affects at most two directed comparisons out of $2^n$. Degree and minimum AND count are different, worst-case measures. The same averaging argument does not apply to them.

**Decision after review.** Stop here for Collatz. The two deterministic comparisons have a short explanation. Even a proof of the proposed middle-bit estimate would not by itself bound the number of survivors beyond the next step or force one fixed orbit to descend. Reopen only with a mechanism that turns the paired information into such a bound. For the separate question about first failure on rings, count nonlinear operations per cell per tick and keep track of memory and reuse.

## Scope and evidence

I checked the prior-art ledger, the earlier board, the Boolean experiments and the collision and representation notes. I searched journal and preprint text, arXiv full text, rStation, public code and Lean sources. Terminology included Boolean polynomial operators, algebraic normal form, parity permutations, 2-adic conjugacy, Boolean monomial systems, interaction graphs, observability over finite fields, influence, edge boundaries, propagation speeds, first-passage comparisons, fixed digit traces, multiplicative complexity, and sequential versus combinational implementations.

I checked the key formulas and quoted theorem scopes in the linked texts. The small example uses direct shortcut iteration. I inspected the external Lean source and cited dependency records without a fresh build. Public platform manuscripts and repository reports carry a different evidentiary status from refereed papers. I did not find a result with the paired test's full quantifiers. That does not establish novelty.

[lag]: https://web.williams.edu/Mathematics/sjmiller/public_html/372Fa15/addcomments/Lagarias_3x%2B1AndItsGeneralizations.pdf#page=5
[bl]: https://websites.umich.edu/lagarias/doc/bernstein.pdf
[sign]: https://rstation.ai/problems/collatz/papers/304
[defr]: https://arxiv.org/pdf/2608.25791#page=3
[anfcode]: https://github.com/tmad4000/claude-mind/blob/cb73330bb9ce996dc0895e77c81df3e77fea7436/simulations/collatz_anf_connection.py#L18-L82
[rule]: https://github.com/WolframInstitute/Rule30PrizeKit/blob/d66a462c99cb3c865f5c6f1b6cfb9a8cdebd932a/equivalents/Rule30Equivalents/AlgebraicDegree.lean#L569-L598
[obs]: https://arxiv.org/pdf/2404.02336#page=3
[reading]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/lean/Collatz/DigitReading.lean#L75-L158
[trace]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/lean/Collatz/DigitTrace.lean#L38-L62
[high]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/lean-mathlib/CollatzAnalysis/HighDigit.lean#L19-L33
[hit]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/research_report/bit_readings.md#L88-L133
[readlog]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/lean/readings_verification.txt#L27-L30
[highlog]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/lean-mathlib/high_digit_verification.txt#L9-L20
[wire]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/lean/Collatz/StreamSensitive.lean#L4-L67
[wires]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/lean/Collatz/StreamWires.lean#L4-L80
[surv]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/research_report/survival_machines.md#L30-L48
[pass]: https://rstation.ai/problems/collatz/papers/194/v1
[mono]: https://arxiv.org/pdf/math/0403166#page=8
[nil]: https://webusers.i3s.unice.fr/~richard/PUBLICATIONS/JOURNALS/2015_Simple.pdf#page=12
[kop]: https://arxiv.org/pdf/2001.09675#page=15
[edge]: https://arxiv.org/pdf/1702.01675#page=2
[and]: https://engineering.yale.edu/application/files/8517/3687/4269/TR1260.pdf#page=4
[span]: https://arxiv.org/pdf/1407.6169#page=15
[projection]: https://github.com/LeanPool/lean-pool/blob/27074af0d88e92e3b516080ae28117298f7d9b9e/LeanPool/BooleanMultiplication/Circuit.lean#L145-L167
[batch]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/research_report/squaring_circuits.md#L118-L175
[fast]: https://www.texmacs.org/joris/nlogn/nlogn.pdf#page=1
[collect]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/research_report/survival_machines.md#L327-L342
[batchlean]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/lean/Collatz/StreamBatch.lean#L39-L96
[seq]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/lean/Collatz/StreamGates.lean#L4-L98
[sw]: https://arxiv.org/pdf/2007.06979#page=14
[badcop]: https://github.com/smangano/numlogic/commit/46dbbd8
[pairs]: ../claude/review/checks/paired_first_descent.py
[itercheck]: ../claude/review/checks/iterate_boolean_measures.py
[lift]: https://arxiv.org/pdf/1511.05893#page=8
