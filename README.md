# numlogic

Research on the binary structure of Collatz iteration. The Mathematica notebooks develop Boolean formulas for fixed-width transitions and explore what happens when another input bit is added. The Lean modules formalize parity lifting, finite descent and merger certificates, and obstructions to bounded merger searches. The Wolfram Language, Python and C++ programs reproduce exact-arithmetic experiments.

The formal work uses the shortcut map $T(n)=n/2$ on even inputs and $T(n)=(3n+1)/2$ on odd inputs. One shortcut step combines an ordinary odd step with its forced division by two. Some notebooks use other clocks or compress longer runs of even steps, so check the local map before comparing stopping times. The Collatz conjecture remains open. Notebook titles containing “proof” refer to exploratory arguments, conjectures, or claims at particular widths.

## Main results

- [What a finite seed forces on a growing Collatz orbit](output/pdf/zero-tail-growth.pdf) shows that sublinear rational recurrence order is equivalent to eventual repetition. For ordinary Collatz, one prefix meeting an explicit square-root test certifies that its recurrence works forever. Whether every positive seed passes remains open. [TeX source](paper/zero-tail-growth.tex) · [Lean results and limits](#finite-seeds-and-exponential-growth)
- [Minimum seeds and ternary histories](#minimum-seeds-and-ternary-histories) gives a growing seed bound for both surviving machines under a condition on prefix multipliers. A two-state correspondence covers an infinite family of long-gap blocks. The general bound still leaves cycles and fast growth open.
- [Arithmetic rules near the Collatz map](output/pdf/nearby-tables.pdf) classifies the five rules within two units preserving binary refinement, gives an infinite family of five-cycles in finite truncations, and proves convergence for a family of one-unit changes. A separate paper proof establishes independence for some finite tables within one part per million of the shortcut. It uses simulation and leaves independence of the explicit simple rules open. [TeX source](paper/nearby-tables.tex) · [Verification](#arithmetic-rules-near-collatz)
- [How close can a PA-independent machine come to Collatz?](output/pdf/pa-machines.pdf) gives three constructions assuming Peano arithmetic is consistent. One changes outputs by at most one on a set of density zero. Another preserves binary parity refinement. A third uses a fixed finite table on which PA can prove that every orbit repeats while universal arrival at 1 is independent. [TeX source](paper/pa-machines.tex) · [Lean results and assumptions](#independence-for-nearby-machines)
- [The universal 7/13 return test](CollatzUniversalReturn.lean) is equivalent to Collatz. For every integer $n>1$, require a positive time $j$ at which at most $7j/13$ of the first $j$ shortcut inputs were odd. There is no deadline. A deadline equal to the bit length fails in every width $w\ge2$ at $2^w-1$.
- [What a finite input forces](#what-a-finite-input-forces) separates escape from cycles. An escaping orbit would contain an integer of every sufficiently large bit length whose odd fraction exceeds $41/65$ at **every** positive time measured from that integer. A weaker multiplier test on arbitrarily large bands is equivalent to eventual periodicity of all positive orbits.
- [What an adaptive Collatz search must remember](output/pdf/adaptive-rule.pdf) proves that the unrestricted parameter search has an infinite branch. Two distinct surviving prefixes always admit a common continuation that separates their return answers. The note also gives a number-theoretic restriction on the parity sequence of an individual seed. [TeX source](paper/adaptive-rule.tex)
- [The 7/13 test for exponents congruent to five modulo eight](#the-713-return-test) holds for a density-one subset and for an explicit infinite family with unrestricted higher bits. Lean proves both results and two small exceptions. The assertion for all sufficiently large exponents in this progression remains open.
- [The unrestricted truncation bound would prove Collatz](#why-the-unrestricted-truncation-bound-would-prove-collatz). Lean proves that even a weaker version, testing only the endpoint with a separate threshold for each fixed cap on the cut value, is equivalent to the conjecture. For the Mersenne problem a height constraint cuts the required exponent range from $m\le13r/4$ to $m<41r/17$.
- [A 5r-step test for Mersenne descent](output/pdf/balanced-record.pdf) recovers the exact state at the last minimum of twice the odd count minus elapsed time. Lean shows that a failed 55% test forces a long segment with excess odd steps from a binary truncation of a power of three. The note reaches the full deadline for almost all members of two related families and proves an obstruction to transferring the result by mergers. The unperturbed Mersenne case remains open. [TeX source](paper/balanced-record.tex) · [Finite scan](CollatzBalancedRecord.csv)
- [Parity balance beyond the first block of Mersenne Collatz trajectories](output/pdf/second-block.pdf) gives a proof that almost all sampled parameters have odd fraction approaching one half in the second block of $k$ steps from $3^r-1$. It treats $r=n$ and $r=1+2\cdot3^n$ separately, with $2^k\le n<2^{k+1}$. It also gives longer time bounds and partial collision estimates. The proposed $N^{1+o(1)}$ collision bound on the original interval and descent for every input remain open. Lean checks the carry reduction. [TeX source](paper/second-block.tex) · [Exact counts](CollatzSecondBlock.csv)
- [Mergers and repeated parity words after a Mersenne rise](output/pdf/crest-clocks.pdf) gives two finite tests for aligning merger clocks, bounds how long distinct states can share parity decisions, and studies repeated blocks separated by arbitrary gaps. The note distinguishes the Lean proofs, the arguments using Diophantine approximation, and the finite experiments. [TeX source](paper/crest-clocks.tex)
- For $r\ge6$, at most 55% odd steps in the first $5r$ steps from $3^r-1$ guarantee a drop below $2^r-1$ within that window. The count condition is sufficient. In the scan through exponent 10,000 it failed at 6 and 17, which both descend by direct iteration. [Lean proof](CollatzMersenneOddBudget.lean) · [Reproduction script](CollatzCrestClocks.py)
- A fixed parity word gives an exact affine map on a binary residue class. Adding another input bit splits the class into two classes with opposite next parities. [Affine lifting](CollatzDescent.lean)
- For the Mersenne start $2^r-1$, the first $r$ shortcut steps reach $3^r-1$. In the family $r=1+2\cdot3^M$, explicit progressions of $M$ realize prescribed numbers of shrinking returns before a merger with a shorter Mersenne start. [Merger progressions](CollatzMersenneHardRealization.lean)
- If $3^r\equiv-37\pmod{2^H}$ and $3^r>4^H$, the post-crest orbit of $2^r-1$ avoids the post-crest orbit of every shorter Mersenne start at all pairs of clocks at most $H$. For each $H$, arbitrarily large even $M$ in the same family satisfy these conditions. [Bounded merger obstruction](CollatzMersenneRationalShadow.lean)
- After leaving a negative-cycle prefix, the original orbit can take an arbitrarily long halving run at a fixed first-shadow depth. The extra odd steps required for an equal-slope merger can increase during this run. Exact experiments construct later mergers on selected refinements. [Second delay proof](CollatzMersenneShadowExit.lean) · [Refinement experiments](CollatzMersenneAfterShadowExperiments.wls)
- In the normalized pair $(729u-1,729u-10)$, each finite odd-tail prefix can occur for some actual hard-family parameter. The full collection of odd $u$ is a larger domain. Convergence of its second coordinate is equivalent to the full Collatz conjecture. [Tail test](CollatzShadowTailTest.lean)
- A $5m$-bit input range has at most $27^m+29^m$ distinct images after $5m$ shortcuts. This bounds how long a nonrepeating orbit can stay in that width. It can exit upward. [Width bounds](CollatzWidthGrowth.lean)

### Arithmetic rules near Collatz

With exact halving and $F(1)=2$, suppose that adding $2^t$ to any input flips its parity at time $t$. Of the five maps satisfying this condition and $|F(n)-T(n)|\le2$, three have explicit cycles disjoint from 1. The candidates left are $T$ and the map $G$ using $(3n+5)/2$ for $n\equiv3\bmod4$ and $T$ elsewhere. The [finite scan](CollatzNearbyChecks.py) checked descent of $G$ through one million inputs. Neither universal convergence nor independence is established for either map.

Two families isolate what can go wrong when extending a Boolean machine to more bits.

- The [parity window](CollatzParityBudget.lean) uses $T(n)-1$ when no prefix within $w$ shortcuts passes the $7/13$ test. For $w\ge2$ every positive input reaches 1 within $(n-1)w$ steps. The edited sets decrease with width. Their intersection is empty exactly if Collatz is true.
- The [arithmetic truncation](CollatzNaturalApprox.lean) keeps full binary refinement, matches arbitrarily many ordinary trajectories through any prescribed finite time and can change an arbitrarily small fraction of residue classes. Every width $10\bmod21$ has a five-cycle. At width 10 it is $667\to1001\to1502\to751\to1127\to667$.

For ordinary Collatz, Section 2 gives a proof-theoretic criterion. PA plus all true $\Pi^0_1$ sentences proves Collatz exactly when some algorithm provably total in PA supplies a sufficient $7/13$ window for every bit width. Correctness of that bound need only hold in the standard integers. Ruling out every such bound would give a stronger obstruction than PA unprovability alone.

Section 4 of the [note](output/pdf/nearby-tables.pdf) proves an existence result for a broader class. Convergence is $\Pi^0_2$-complete for finite tables with exact halving, strictly increasing odd steps and arbitrarily small exceptional density. In the one-part-per-million specialization, $0\le T(n)-F(n)\le10^{-6}n$ for every input and the rules agree through $10^6$. Some true cases are independent even of PA plus all true $\Pi^0_1$ sentences. **The compiler and independence argument are paper proofs.** They use general computation on odd multiples of three. No particular independent table is enumerated. The Lean files check the arithmetic families and restrictions on this simulation.

### Finite seeds and exponential growth

Take either of the two maps above. Let $y_i=F^i(x)$ and let $s_i$ count the odd inputs before clock $i$. Write $c_i=0$ on even inputs and $1$ or $5$ for the additive numerator on odd inputs. Define

$$
 z_i=2^i3^{i-s_i},\qquad v_i=z_i y_i,\qquad b_i=z_i c_i.
$$

Then $v_{i+1}=3v_i+b_i$ and $2^i$ divides $v_i$. For an integer polynomial $P$ of the forward shift, put $W(P)=\sum_j |p_j|6^j$. If $P\ne0$ annihilates $b$ at indices $0,\ldots,N-1$ and $W(P)x<2^N$, then [Lean proves](CollatzHankelGrowth.lean) $3y_N\le5W(P)$. The key use of the zero tail is that the same small $x$ works at every precision. The integer $(P(E)v)_0$ must be divisible by $2^N$ and have absolute value less than $2^N$, so it vanishes.

**Unrestricted coefficients.** If $x<2^w$ and the first $n$ terms of $b$ admit a homogeneous rational linear recurrence of order $r$, then

$$
 n<16r+3+w\quad\text{or}\quad y_n<2^{18r+5}.
$$

Thus $y_n\ge2^{\lfloor n/k\rfloor}$ implies $n<(18r+5)k+w$ for every positive integer $k$. The coefficients may change with $n$. Sublinear order along any unbounded subsequence of horizons excludes sustained exponential growth. It remains open whether every positive seed admits such a subsequence. High order can persist well past the last input bit. For example, [Lean proves](CollatzRankExample.lean) that $x=2^{2k}-1$ on $T$ has order at least $2k$ through $3k$ clocks for $k>0$, with $y_i^3\ge x^3(9/8)^i$ throughout. The seed varies in this construction.

**Outside Lean.** The [research note](output/pdf/zero-tail-growth.pdf) uses the Subspace Theorem to show that at most a fixed number of even inputs in $n$ steps forces $x\ge2^{(1-\epsilon)n}$ for each $\epsilon>0$ and large enough $n$. [Lean checks](CollatzSparseEvens.lean) the two-machine identity and the deductions from the explicit number-theoretic hypothesis `Separation`. Every fixed seed has a growing number of even inputs in $[a,2a)$. A separate paper proof covers arbitrary gaps between periodic intervals. On a nonrepeating orbit, a fixed number of disjoint periodic intervals with total period length $o(n)$ can cover at most $(1-1/\log_2 3)n+o(n)$ of the first $n$ parities. For constant-parity intervals the result permits repeated states, so the number of parity changes in $[a,2a)$ also tends to infinity.

**An unresolved special case.** Require each aligned pair of consecutive odd gaps to be $(1,2)$ or $(2,1)$. At the pair boundaries write $w=(y+5)/2$ on $T$. [Lean checks the correspondence](CollatzBalancedPairs.lean) with $8w'=9w+e$, $e\in\{0,1\}$, including a realization on $G$. An infinite path would grow exponentially and every sum of at most seven $w_i$ would determine its index multiset. This forces $w_0\ge121464$ by counting, with no upper limit on the remaining candidates.

### What a sublinear recurrence bound would prove

Let $L(n)$ denote the **least** order of a homogeneous rational recurrence valid on the first $n$ terms of $b$. Coefficients can vary with $n$. For each seed of either map [Lean proves the equivalence](CollatzOrderDichotomy.lean)

$$
 L(n)=o(n)
 \quad\Longleftrightarrow\quad 2L(n)\le n\ \text{eventually}
 \quad\Longleftrightarrow\quad L(n)\ \text{is bounded}
 \quad\Longleftrightarrow\quad \exists i<j,\ y_i=y_j.
$$

The [Berlekamp–Massey jump rule](https://crypto.stanford.edu/~mironov/cs359/massey.pdf#page=3) gives $L(n)+L(n+1)=n+1$ whenever the order increases. Thus an eventual half-length bound freezes the order. The earlier endpoint estimate then bounds the orbit, forcing a repeat. Conversely, a repeat gives $z_i b_{k+j}=z_j b_{k+i}$ for every $k\ge0$. This rules out divergence if proved for every input, while permitting cycles other than $1,2$.

**A single prefix can suffice for ordinary Collatz.** For $x<2^w$, [Lean proves](CollatzOrderBounds.lean) that an order-$r$ recurrence matching $n$ terms predicts the entire sequence with its original coefficients whenever

$$
 n\ge\max\{(r+1)^2,\ 16r+3+w\}.
$$

The extra coordinate $z$ obeys $z_{i+1}=6z_i-4b_i$. The Boolean condition $b_i(b_i-z_i)=0$ is linear in the pairwise products of the $r+1$ register coordinates. The quadratic length guarantees that this constraint continues forever. The second threshold uses the finite seed to recover every later bit of the actual orbit.

For $n\ge2(515+w)$ every ordinary Collatz seed satisfies $L(n)\le n+1-\sqrt n$. A nonrepeating orbit also satisfies $L(n)>\sqrt n-1$. The upper bound remains linear. For either map, on a nonrepeating orbit, $\liminf L(n)/n=0$ is equivalent to $\limsup L(n)/n=1$. Sublinear order on a subsequence with bounded ratios of successive lengths would already force a repeat.

**Exact checks.** If the orbit first enters $\{1,2\}$ at time $t$, [Lean proves](CollatzRepeatOrder.lean) $L(n)=t+2$ for every $n\ge2t+3$. For [seed 27](CollatzOrderExamples.lean) this gives 71 from length 141 on $T$ and 49 from length 97 on $G$. Run [the exact rational checks](CollatzOrderChecks.py) with `python3 -B CollatzOrderChecks.py`. The script also builds a family of finite words that delay the first failure of the Boolean test for quadratically many clocks in the register size. The seed changes with the word. See pages 8–10 of the [note](output/pdf/zero-tail-growth.pdf) for the proofs and the distinction between finite examples and a fixed input.

### Minimum seeds and ternary histories

For either surviving map $F$, let $m_F(t)$ be the least integer $x>1$ with $F^j(x)\ge x$ through shortcut clock $t$. [Lean proves](CollatzMinimumSeed.lean) that escaping every fixed seed cap is equivalent to convergence of every positive input. **The unrestricted bound remains open.** The following results use individual finite segments, with no random trajectory assumption.

**A longer correspondence.** A gap counts shortcut clocks from one odd input to the next. Pair odd inputs by $\phi(x)=3x-2$. As long as the gaps are 1 and 2, the two paths keep that pairing at odd inputs. The minimum-seed bounds for this short-gap subsystem are equivalent, including all ternary residue classes on the $G$ side. A way to include starts outside the image of the pairing is $G(2x-3)=\phi(x)$ for odd $x>1$. In [the exact transfer](CollatzShortConjugacy.lean), survival from $2x-3$ for $t+1$ short clocks means that $T$ from $x$ avoids the long-gap row for $t$ input clocks and $3T^i(x)\ge2x-1$ for $0\le i\le t$.

At the first long gap, the paired paths have opposite parity after three clocks. Some return to the pairing. For every $k\ge0$, the following gap blocks have the same total duration $3k+5$.

$$
 T:\ (4,\underbrace{3,\ldots,3}_{k},1)
 \qquad\longleftrightarrow\qquad
 G:\ (3,\underbrace{3,\ldots,3}_{k},2).
$$

Inside this block the corresponding odd values satisfy $Y=6x-1$. At its end they satisfy $Y=3x-2$ again. The two machines can have different minima inside a block.

**Ternary information on a single path.** Write $y_i$ for the odd states, $a_i$ for the gaps, $S_i=\sum_{j<i}a_j$ and $M_i=3^i/2^{S_i}$. Each step satisfies $2^{a_i}y_{i+1}=3y_i+c_i$, with $c_i=5$ for $G$ at gap 1 and $c_i=1$ otherwise. The last $k$ gaps determine the endpoint modulo $3^k$. For short $T$ gaps, [the converse holds](CollatzTernaryHistory.lean). The last trit gives the last gap, then division by 3 reveals the preceding state one trit less precisely. At paired endpoints one extra trit on $G$ conveys exactly the same information.

For a segment of distinct odd states, let $N(H)$ count visits below $H$. A visit below $3^k$ is determined by its $k$-gap history, apart from the first $k$ indices. Counting possible histories bounds the logarithm of the support, also called order-zero Rényi entropy. In the paired family the two states of the gap automaton have transition counts $((2,1),(1,1))$. Squaring this matrix sends $(8,5)$ to $(55,34)\le7(8,5)$, including room to count partial blocks. For arbitrary gaps, [a second proof](CollatzGapOccupancy.lean) weights binary parities by 3 and 2. Each visit below $2^w$ either completes $k$ gaps quickly, maps to a smaller visit below $6\cdot3^k$, or lies in the last $k$ positions. Recursing on the smaller visits gives the third row.

| Allowed gaps | Lean bound $N(B^m)\le 2A^m$ | Critical exponent $\log_A B$ |
| --- | --- | ---: |
| Any two fixed positive gap sizes | $A=2,\ B=3$ | 1.58496 |
| Short gaps and the paired blocks above, including partial blocks | $A=7,\ B=9$ | 1.12915 |
| All positive gaps on either machine | $A=2^{491},\ B=2^{512}$ | 1.04277 |

**The growing lower bound.** Suppose all odd states are distinct and stay at least as high as $x=y_0$. Select any $r$ different indices with $M_i\le U$. [The finite inequality](CollatzSeedBound.lean) gives, for $2A^m<r$,

$$
 B^m \le 2U\max\{x,B^L+1\}, \qquad L=10,\ 22,\ 24
$$

respectively. Indeed, one selected state must reach $B^m$. The [reciprocal-sum proof](CollatzGapCorrection.lean) controls the accumulated additive error at every index. High states cost a convergent geometric series. At low states the factors are at most $(y_i+2)/y_i$ and telescope when the distinct odd inputs are sorted. The constants are conservative, especially $B^L=2^{12288}$ for arbitrary gaps.

It follows that **the minimum seed over such segments tends to infinity with $r$** if $U=K r^\beta$ for fixed $K$ and nonnegative rational $\beta<\log_A B$. The Lean version clears denominators by raising to an integer power. The selected indices can be arbitrarily far apart. In particular, if the unrestricted bound fails, [remaining_cases](CollatzMinimumSeed.lean) produces a no-drop path above 1 that either repeats or, for every $\beta<512/491$ as above and every fixed $K$, eventually has fewer than $r$ indices anywhere with $M_i\le K r^\beta$.

**A linear bound that permits repeats.** If $1\le M_i\le2$ for **every** prefix through $n\ge26{,}244$ complete gaps, then [Lean proves](CollatzBalancedGaps.lean) $n<108x$ on either machine. No distinctness or initial height assumption is needed. The normalized height $y_i/M_i$ increases by $c_i/(3M_i)$ per gap, giving $x+i/6\le y_i\le 2x+10i/3$. The band forces all gaps to be 1 or 2. For $k=3^m$, $m\ge6$, and $n\ge36k$, suppose $x\le k$. The first $k+1$ odd states are below $6k$ and the last reaches at least $6k$. A repeat in the initial part would trap the orbit there. Distinctness would put $k+1$ visits below $3^{m+2}$, where the ternary bound allows at most $2\cdot 2^{m+2}\le k$. Thus $x>k$. Choosing the largest such $k$ gives the result for every $n$ in range.

This band selects exactly one gap word at each length, with $S_i=\lfloor\log_2(3^i)\rfloor$. Every finite word of that form occurs. With $C_0=0$ and $C_{i+1}=3C_i+2^{S_i}$, solve $3^n x+C_n\equiv2^{S_n}\pmod{2^{S_n+1}}$ for the least positive $T$ seed. The congruence makes the endpoint odd. Working back through the powers of two forces all the specified gaps. Pairing by $3x-2$ gives a $G$ realization. At $n=26{,}244$ the exact check found a 41,595-bit least $T$ seed. This construction and the next counting comparison are arguments outside Lean.

**A widening band, also allowing repeats.** [The widening theorem](CollatzBalancedGaps.lean) allows arbitrary positive gaps. For every $U=16^m$ with $m\ge9$ it gives

$$
 n\ge9U^{26},\qquad 1\le M_i\le U\quad(0\le i\le n)
 \quad\Longrightarrow\quad x>U^{24}.
$$

Indeed, $x+i/(3U)\le y_i\le U(x+5i/3)$. If $x\le U^{24}$, the first $U^{24}+1$ odd states are below $3U^{25}$ and the final one reaches that height. Thus the initial states are all distinct. The unrestricted visit estimate with $w=100m+2$ and $k=63m-1$ allows at most $U^{24}$ distinct visits below $2^w=4U^{25}$, a contradiction. This gives a growing seed bound even for many different gap words at each length. The starting scale $U=16^9$ makes the theorem asymptotic in practice.

**Why counting alone leaves a gap.** Consider $2h$ short gaps with exactly $h$ of each kind and at least as many ones as twos in every prefix. There are $\binom{2h}{h}/(h+1)$ such words, giving one bit per gap in the limit. Every prefix has $S_i\le3i/2$ and hence $M_i\ge(3/\sqrt8)^i$. Among any $r$ distinct indices one is at least $r-1$. Thus $r$ is bounded whenever all selected multipliers are at most $K r^\beta$, for any fixed $K,\beta$. Every finite word here is realizable by the parity bijection, including a final odd bit. Each has arbitrarily high lifts with distinct odd states since the affine functions for different indices have different slopes. These words have the full exponential rate of the binary gap language and are distinguishable in ternary. Whether a **fixed small positive integer** can continue indefinitely remains the missing arithmetic question.

Long blocks introduce an additional obstruction. Put $x=49{,}617{,}665{,}019+2^{36}h$. [A simultaneous merger](CollatzPairedCollision.lean) sends $x,x+4$ to the same $T$ endpoint after 35 shortcuts and sends $\phi(x),\phi(x+4)$ to the same $G$ endpoint. All four paths stay strictly above their starts through the merger. The larger member of either pair can never be the minimum survivor at any horizon. The same exclusion holds for the larger of the two $G$ predecessors $2x-3,2x+5$.

Run [the exact checks](CollatzMinimumSeed.py) with `python3 CollatzMinimumSeed.py`. The table uses **complete odd gaps**, which differ from the shortcut horizon in $m_F(t)$. Rank is the largest $r$ for which at least $r$ of the multipliers $M_1,\ldots,M_n$ are at most $r^{26/25}$. It can fall when the minimizing seed changes.

| Gaps $n$ | Least $T$ seed | Rank | Least $G$ seed | Rank |
| ---: | ---: | ---: | ---: | ---: |
| 50 | 703 | 46 | 3,915 | 49 |
| 100 | 270,271 | 16 | 36,219 | 17 |
| 140 | 1,126,015 | 28 | 1,703,675 | 96 |

### Independence for nearby machines

These constructions use a Rosser sentence $R$ for Peano arithmetic (PA). A code $p$ is bad when it proves $R$ and no $q\le p$ proves its negation. Each test is finite. Under consistency, there are no bad codes, yet PA can neither prove nor refute the universal claim. The [research note](output/pdf/pa-machines.pdf) explains how to make termination equivalent to that claim.

| Construction | What it preserves | What changes |
| --- | --- | --- |
| [One-unit changes](CollatzUnitGuard.lean) | Every even step, the $1,2$ cycle and the ordinary map on a density-one set | Some odd steps use $(3n-1)/2$. The next-bit parity split fails at 5 and 7. |
| [Parity refinement](CollatzDyadicGuard.lean) | Every even step, every parity split, and the original map on 13 of 16 classes under consistency | Three classes change in the terminating baseline. An activated check would create an explicit nontrivial cycle. |
| [Fixed affine table](CollatzSparseMachine.lean) | Every even step, the $1,2$ cycle and agreement outside a set of residue classes of arbitrarily small positive density | Each desired tolerance uses its own finite table. The exceptional classes can simulate a register program. |

The one-unit program looks ahead twice the input bit length $\ell(n)$. With no bad codes it reaches 1 in at most $2n\ell(n)$ steps. For $w\ge2$, verifying the codes through $3w$ suffices for all positive inputs below $2^w$. Termination of the single input $2^w-1$ rules out bad codes through $w$. The same independence argument applies to the universal 7/13 return even with the deadline $26n\ell(n)+2$.

Two limits explain why the examples differ. Agreement on a density-one set forces exact equality for any fixed finite affine table, and for any map whose low output bits are locally determined by finitely many low input bits. Also, an output change of at most one cannot preserve all the first parity splits with the same output parities at 0 and 1.

**Verification boundary.** [Lean](CollatzIndependence.lean) checks the dynamics, counts, rigidity statements and the reduction from a register program satisfying an explicit restart specification. The [Rosser argument](CollatzRosser.lean) works with abstract sentence codes, a proof checker, arithmetic rules and a diagonal fixed point. The PA instantiation, internal PA proofs of the reductions, and compilation of the proof checker into a concrete register program are paper arguments. The original two-branch Collatz conjecture remains open. The results do not establish its independence.

### What a finite input forces

Let $s_t(y)$ count the odd inputs in the first $t$ shortcut steps from $y$, and let $M_t(y)=3^{s_t(y)}/2^t$. [CollatzZeroTail.lean](CollatzZeroTail.lean) proves the following statements for an individual orbit from $x$ with no repeated state.

* $M_t(x)$ tends to infinity. This holds even along arbitrarily sparse subsequences of times.
* For **each** $w\ge485$ with $2x<2^w$, the orbit visits a $w$-bit integer $y$ such that, with $m=\lceil w/5\rceil$ and $C_m=27^m+29^m$,

$$M_t(y)>1+\frac{1}{9C_m}\qquad\text{for every }t>0.$$

  The same $y$ works for all $t$. Every later value exceeds $y+y/(9C_m)$. Since $3^{41}<2^{65}$, every such prefix also satisfies $65s_t(y)>41t$. The witness may change with the bit length. The cutoff 485 is a sufficient width for the estimates, with no limit on the time to reach that width or to find a return.

**How the proof uses finite inputs.** Once a value fits in $5m$ bits, all higher input bits are zero. The [width bound](CollatzWidthGrowth.lean) then allows at most $C_m$ visits below $32^m$ on a nonrepeating orbit. Advancing each visit by $5m$ clocks gives distinct outputs from the same finite set. Summing the resulting bounds over successive size ranges controls the accumulated contribution of the odd-step $+1$. On any nonrepeating segment whose inputs stay above or at $32^{96}$, the actual growth factor is at most $9/8$ times the parity multiplier, for any segment length.

Consider a band $[W/2,W)$ with $32^{97}\le W\le32^m$ and $2x<W$. At its last upward crossing of $W/2$ the orbit lands at or below $3W/4$. If each visited point in the band admitted a positive time with $M_t\le1+1/(9C_m)$, concatenate $C_m$ such segments. Their combined multiplier stays at most $9/8$. Including the additive correction, each endpoint is at most $(3W/4)(9/8)^2<W$. This gives $C_m+1$ distinct visits below $32^m$, a contradiction. Intermediate values may leave the band.

**What remains open.** Lean proves that every positive orbit eventually repeats if and only if there are arbitrarily large $W$ for which some $m$ with $W\le32^m$ gives a successful relaxed test for **every** integer in $[W/2,W)$. Each integer may take its own time. Establishing those bands remains open. Any positive cycle passes the relaxed test over a full lap, so one must also prove that every positive cycle contains 1 to obtain the universal 7/13 conclusion.

**A check on the binary argument.** [CollatzTailControl.lean](CollatzTailControl.lean) proves the same affine lifting rule for the shortcut maps with odd branch $(3n+c)/2$ for odd $c$. With $c=5$, the finite seed $19$ follows $19\to31\to49\to76\to38\to19$. Its repeating parity block $11100$ never gives a positive prefix at or below $7/13$. The zero tail and the lifting rule alone therefore leave room for failure. This example concerns a different map.

### The 7/13 return test

Put $r=8k+5$. Starting at the crest $3^r-1$, the first three shortcut inputs are even, odd, even. The next state is

$$X(k)=(3^{8k+6}-1)/8.$$

Write $b_j$ for the number of odd inputs in the first $j$ shortcuts from $X(k)$ and $w$ for its bit length. The question is whether some $1\le j\le w$ has $13b_j\le7j$. Equality counts as a return. Write $\tau(k)$ for the first such positive time without the width restriction, or infinity if none exists.

**Why this matters for descent.** The [tilted record theorem](CollatzTiltedRecord.lean) applies to every $r\ge13$. If the crest stays at least $2^r-1$ for $5r$ steps, take the last minimum $t$ of $13s_t-7t$ in that window, with $s_t$ counting odd inputs from the crest. The state there is the odd integer

$$x=2\left\lfloor\frac{4\cdot3^m+2^t}{8\cdot2^t}\right\rfloor+1,\qquad m=r+s_t.$$

The [carry proof](CollatzTiltedCarry.lean) bounds the ordinary normalized error by $7463/6005<5/4$. Comparing the record with the first even step bounds the contribution of the initial minus one by $1/2$. These estimates force the displayed rounding. The [width proof](CollatzTiltedWidth.lean) gives $t<4r$ and $r\le\operatorname{bits}(x)\le5r-t$. Every positive prefix up to that width must have odd fraction strictly greater than $7/13$. When $t=3$ in our progression, $x=X(k)$. A return excludes this choice of record. Later records still need separate control.

**A uniform bound on exceptions.** In any $8192^n$ consecutive parameters starting at $a\ge2n$, at most $7883^n$ miss the width deadline. For arbitrary $a$ the allowance increases by at most $2n$. These [Lean bounds](CollatzTiltedDensity.lean) imply density zero for misses, uniformly in the interval start, by covering arbitrary intervals with blocks of the next larger size.

The key identity is that changing $k$ to $k+2^t$ changes $X$ by an odd multiple of $2^{t+2}$. The two trajectories have the same first $t+2$ decisions and opposite next decisions. The first two decisions are always odd. Weighting each odd step by seven and each even step by six gives total weight $49\cdot13^t$ at time $t+2$ across any $2^t$ consecutive parameters. For $t=13n$, a miss with $k\ge2n$ must have at least $7n+2$ odds by that time. Each costs at least $49(7^7 6^6)^n$, and $13^{13}/(7^7 6^6)<7883$.

**An infinite family with a pointwise guarantee.** For every $k\ge2$ having at most two ones in its lowest 2,290 binary positions, [Lean proves](CollatzTiltedSparse.lean) $\tau(k)\le\min(w,2292)$. All higher bits are free. The [kernel-checked certificate](CollatzTiltedChecks.lean) uses the fact that a return at $j$ survives every change to the parameter above its lowest $j-2$ bits. Since $\tau(0)=91$, only 89 choices for the first set bit can change this return. For each choice the next search stops at its own return time minus two. This leaves 4,892 pairs to check. Small parameters have their own deadline check.

**What the finite calculations establish.** The [Python certificate](CollatzTiltedSparse.py) extends the argument to at most three ones in the low 3,729 bits, or at most three zeros in the low 3,349 bits. The respective return bounds are 3,731 and 3,351. Only $k=0,1$ miss the deadline in the first family and none do in the second. The three-bit certificates use exact Python arithmetic and are separate from the Lean proof. An independent [scan](CollatzTiltedFamily.py) of $0\le k<2^{20}$ found just two misses. At $r=5$ the width is 7 and the first return is 91. At $r=13$ the width is 20 and the first return is 23. Both misses are also proved in Lean.

**The remaining gap.** The same pairing [forces a delay](CollatzTiltedDelay.lean) in every block of $2^t$ parameters. Some member begins with $t+2$ consecutive odd steps, hence cannot return before $\lceil13(t+2)/7\rceil$. No fixed lookahead suffices. The density estimate still permits infinitely many exceptions. A proof for the entire progression would have to control the continuation once all free binary digits of the individual parameter have been consumed.

### Can the adaptive search terminate?

Call a $t$-bit prefix $a$ **live** when $\tau(a)>t+2$. The search adds a new highest set bit $i$ to $k$ if $k<2^i$ and $k$ is live at depth $i$. [Lean proves](CollatzAdaptiveBranch.lean) that the visited parameters in $[2^t,2^{t+1})$ are exactly $2^t+a$ for live $a<2^t$. Every positive parameter missing the width deadline must be visited.

The unrestricted search has an infinite branch beginning $0,1,5,21,149,32917,\ldots$. At each node let $h=v_2(X(k)+1)$ and set bit $h-2$. The initial odd run grows by at least one. Each step changes the integer, so this leaves open whether every sufficiently large fixed $k$ returns by its own width.

**Exact streaming tests.** [Lean proves](CollatzAdaptiveMemory.lean) that any two distinct live $t$-bit prefixes give different answers on some common extension of at most $3t+20$ bits. A deterministic machine reading from low to high and reporting survival at each depth needs at least $2^{6n}$ states at depth $13n$. The [research note](output/pdf/adaptive-rule.pdf) gives a sharper counting argument and a separate application of the Subspace Theorem to recurrences for the weighted parity digits. Those two arguments have not been formalized. The machine bound concerns exact answers at every depth. An argument specific to the final zero continuation of an integer could avoid this requirement.

### Why the unrestricted truncation bound would prove Collatz

Write $Z(m,u)=2\lfloor 3^m/2^{u+1}\rfloor+1$ and let $b_j$ count the odd inputs in the first $j$ shortcut steps from $Z(m,u)$. Section 2 of the [balanced-record note](output/pdf/balanced-record.pdf) proposes an eventual bound on the maximum score over all cuts and admissible lengths. Consider just this fragment.

> For every fixed integer $A$ there is a threshold $M(A)$ such that for every $m\ge M(A)$ and $u\ge1$ with $Z(m,u)\le A$, if $2b_i>i$ for every $1\le i\le5m$, then $28b_{5m}-15(5m)\le2m+15$.

This statement is [equivalent to Collatz](CollatzPowerPrefixes.lean). Every positive integer occurs as a leading binary block of arbitrarily late powers of three. The integer proof finds two powers whose normalized leading digits are close enough that repeatedly multiplying by their normalized ratio cannot skip the desired interval. Appending one bit therefore produces any fixed odd $z\ge3$ as a cut infinitely often.

If $z$ were the least positive counterexample, it would be odd and all its iterates would be at least $z$. Each odd step at $x\ge3$ multiplies by at most $(10/3)/2$, so $2^j\le(10/3)^{b_j}$. Since $(10/3)^4<2^7$, every positive prefix satisfies $4j<7b_j$. Its score exceeds $j$, hence at $j=5m$ it beats $2m+15$ whenever $m>5$. Taking $A=z$ contradicts the fragment. Conversely, if every seed converges, the finitely many seeds up to $A$ reach the $1,2$ cycle in uniformly bounded time. Their scores then decrease by two every two steps. This reverse implication uses the fixed cap.

**How long can the gaps be?** Lean also proves that arbitrarily long consecutive runs of $P(m)\le5m$ would imply Collatz. Here $P$ is the note's maximum score. Even testing just the endpoint suffices. For a prescribed prefix $a$, choose $q=3^b/2^d$ with $1<q<(a+1)/a$ and fix $K$ with $q^K>4a$. For any starting exponent $N$, divide $3^N$ by a power of two to put it in $[1/4,1/2)$. Multiplying by $q$ repeatedly must enter $[a,a+1)$ within $K$ steps. The prefix therefore occurs between $N$ and $N+bK$. A least counterexample would force $P(m)>5m$ with bounded gaps, but the bound depends on that unknown seed. The observed run from 438 through 4095 cannot settle the question.

**A smaller sufficient test for Mersenne descent.** Suppose the orbit from $3^r-1$ stays above or at $2^r-1$ throughout the $5r$ window and the odd-count budget fails. At the last minimum of the parity balance we must have $Z\ge2^r-1$ and $3\nmid Z$. Let $u$ be the elapsed time, $d\ge1$ the deficit of odd steps relative to even steps, and $m=r+(u-d)/2$. Then $2^{r-1+u}\le3^m$. Using $3^{41}<2^{65}$ gives

$$17m+41(d-1)<41r.$$

Thus a candidate must retain at least $r>17m/41$ binary digits. A fixed seed can no longer recur at arbitrarily large $m$ under these constraints. [The conditional theorem](CollatzReachableCut.lean) keeps the exact remaining length $L=5r-u$ and threshold $2m+15d$. Proving the score bound on this smaller domain remains open.

## Mathematica notebooks

Open the `.nb` files in Mathematica. They are working notebooks with saved inputs, outputs, and exploratory notes. [CollatzConsise.nb](CollatzConsise.nb) is a starting point for the Boolean generator. [CollatzJacobsthalNumbers.nb](CollatzJacobsthalNumbers.nb) develops the bucket-index calculations. The two MUnit notebooks load `CollatzBinary/CollatzBinary.m` from a separate checkout.

| Notebook | Contents |
| --- | --- |
| [BoolProb.nb](BoolProb.nb) | Explores Boolean normal forms, expression size, and probability estimates for high-bit predicates. The product rule used in the estimates assumes independence. |
| [BooleanAdder.nb](BooleanAdder.nb) | Prototypes Boolean full-adder formulas and vector addition with explicit carries. Some examples call an external `symbolic2Matrix` helper. |
| [BooleanLogicAndCollatz.nb](BooleanLogicAndCollatz.nb) | Journal-article scaffold with a project abstract on width-by-width Boolean Collatz formulas and placeholder sections on Collatz and circuits. |
| [ColatzTes.nb](ColatzTes.nb) | MUnit tests comparing the seven-bit Boolean transition with numerical Collatz evaluation. |
| [ColatzTest.nb](ColatzTest.nb) | MUnit tests for the Boolean generator at five, nine, and twelve bits. A saved five-bit comparison differs at input 25. |
| [Collatz.nb](Collatz.nb) | Generates numerical trajectories and minimizes truth tables to obtain bit-transition formulas for small widths. |
| [CollatzConsise.nb](CollatzConsise.nb) | Builds and iterates the Boolean Collatz generator. Includes formula-construction tools, high-bit experiments, and cycle questions. |
| [CollatzCycles.nb](CollatzCycles.nb) | Iterates Boolean formulas at fixed widths and inspects the resulting expressions and cross terms in a cycle investigation. |
| [CollatzData.nb](CollatzData.nb) | Collects sample trajectories and counts or groups their lengths and binary-digit behavior. |
| [CollatzFinal.nb](CollatzFinal.nb) | Develops symbolic rules for the highest three output bits and checks their width-by-width recurrence. |
| [CollatzJacobsthalNumbers-scratch.nb](CollatzJacobsthalNumbers-scratch.nb) | Scratch calculations for classifying bucket transitions and indexing their inverse or related sequences. |
| [CollatzJacobsthalNumbers.nb](CollatzJacobsthalNumbers.nb) | Defines bit-width buckets and their transition indices. Studies the three cases, their Jacobsthal boundary formulas, and example bucket graphs. |
| [CollatzLogic.nb](CollatzLogic.nb) | Tabulates Boolean transition formulas for successive input and output widths up to eleven and twelve bits. |
| [CollatzLogicGenerator.nb](CollatzLogicGenerator.nb) | Implements a recursive generator for low and high output-bit formulas across input widths. |
| [CollatzPatterns.nb](CollatzPatterns.nb) | Looks for recurring high-bit terms and for the way new variables enter Boolean formulas when the width increases. |
| [CollatzProofs.nb](CollatzProofs.nb) | Works through finite-width transition arguments for two to five input bits and follows cases that reach larger widths. |
| [Fermat.nb](Fermat.nb) | Standalone symbolic scratch notebook expanding binary-digit expressions for sums of squares and higher powers. |
| [ProofOfCollatz.nb](ProofOfCollatz.nb) | Develops candidate inductive formulas for the high output bits and examines Boolean exclusions and cross terms. |
| [ProvingCollatzRecurrence.nb](ProvingCollatzRecurrence.nb) | Models Collatz transitions with a vector full adder and a right shift to compare numerical and symbolic recurrence formulas. |
| [ProvingCollatzRecurrence2.nb](ProvingCollatzRecurrence2.nb) | Continues the full-adder and shift approach with alternate carry and Boolean normalization formulas. |
| [bcolatzScratch.nb](bcolatzScratch.nb) | Scratch implementation of a Collatz bit generator with large-width and formula-size experiments and an incomplete base-three follow-on. |
| [collatz3Proof.nb](collatz3Proof.nb) | Tests symbolic Boolean substitutions and minimization in a small-width Collatz derivation. |
| [proof1forcollatz.nb](proof1forcollatz.nb) | Gives an elementary argument that the binary representation of $3n+1$ for positive odd $n$ contains at least two zero bits. |
| [scratchBoolean.nb](scratchBoolean.nb) | Empty Mathematica scratch notebook. |
| [volumecurves.nb](volumecurves.nb) | Standalone notebook defining and plotting normalized Monday and Tuesday volume curves. |

## Lean modules

| File | Contents |
| --- | --- |
| [CollatzDescent.lean](CollatzDescent.lean) | Defines the shortcut map, parity counts, and affine lifting. Proves the parity-word bijection and gives reusable descent certificates. |
| [CollatzRunDescent.lean](CollatzRunDescent.lean) | Evaluates all-odd runs from $2^rq-1$ and subsequent halving runs. Tracks odd counts and proves bucket-drop bounds. |
| [CollatzBucketBounds.lean](CollatzBucketBounds.lean) | Relates convergence to per-width descent bounds. Checks small buckets and constructs delayed first drops. |
| [CollatzCoalescence.lean](CollatzCoalescence.lean) | Gives exact mergers for neighboring or related inputs and transfers convergence through a common future. |
| [CollatzCoefficient.lean](CollatzCoefficient.lean) | Gives the affine carry formula, bounds runs of expanding parity blocks, and compares inverse costs after a common future. |
| [CollatzSecondBlock.lean](CollatzSecondBlock.lean) | Proves the shifted carry identity, its error and floor bounds at a record low of the multiplier, and the odd-step surplus forced by an interval without a new record. |
| [CollatzBalancedRecord.lean](CollatzBalancedRecord.lean) | Bounds the shifted carry by less than two units at a minimum of the parity balance, recovers the exact odd state, and gives a conditional descent test for the full $5r$ window. |
| [CollatzCutObstruction.lean](CollatzCutObstruction.lean) | Proves the odd-step surplus for any seed at least three that never descends and the two directions of the bounded-cut test given prefix occurrence. |
| [CollatzUniversalReturn.lean](CollatzUniversalReturn.lean) | Proves the equivalence of the unrestricted 7/13 return test and convergence, and gives a counterexample to the bit-length deadline in each width. |
| [CollatzZeroTail.lean](CollatzZeroTail.lean) | Bounds the additive correction on high, nonrepeating orbits. Proves a multiplier obstruction in every sufficiently large bit length and an equivalent test for eventual periodicity on arbitrarily large bands. |
| [CollatzTailControl.lean](CollatzTailControl.lean) | Proves affine lifting with a variable additive constant and exhibits a finite-input 7/13 failure for the shortcut $3n+5$ map. |
| [CollatzRosser.lean](CollatzRosser.lean) | Derives both Rosser unprovability conclusions and transfers them along internally proved equivalences in an abstract proof system. |
| [CollatzUnitGuard.lean](CollatzUnitGuard.lean) | Proves the one-unit rule, time and width bounds, an increasing odd orbit for a bad code, and rigidity under the first parity split. |
| [CollatzDyadicGuard.lean](CollatzDyadicGuard.lean) | Constructs cycle traps preserving binary refinement. Proves halting equivalences for a terminating baseline and the exact Collatz baseline. |
| [CollatzRegisterTable.lean](CollatzRegisterTable.lean) | Verifies a finite affine representation of register instructions and checks register updates using coprime factors. |
| [CollatzSparseMachine.lean](CollatzSparseMachine.lean) | Embeds a source map in sparse exceptional classes. Proves entry from every positive start, simulation, repetition transfer and finite table preservation. |
| [CollatzIndependence.lean](CollatzIndependence.lean) | Proves density zero, the bounded and unbounded 7/13 equivalences, and two rigidity results. Combines the Rosser and register constructions with explicit hypotheses. |
| [CollatzTwoUnit.lean](CollatzTwoUnit.lean) | Derives periodicity of bounded changes from binary refinement, proves a sharp density lower bound and classifies the five rules within two units. Proves that no injective relabeling embeds the ordinary map in the surviving alternative. |
| [CollatzShortConjugacy.lean](CollatzShortConjugacy.lean) | Transfers short-gap minimum bounds and verifies a family of returns through long gaps. |
| [CollatzPairedCollision.lean](CollatzPairedCollision.lean) | Certifies simultaneous 35-clock mergers and excludes the larger starts at every horizon. |
| [CollatzTernaryHistory.lean](CollatzTernaryHistory.lean) | Recovers ternary digits from gap histories and proves exact decoding for short Collatz gaps. |
| [CollatzHankelBox.lean](CollatzHankelBox.lean) | Finds a small nonzero integer relation on a rectangular array and propagates it along a rational recurrence. |
| [CollatzHankelGrowth.lean](CollatzHankelGrowth.lean) | Turns the dyadic divisibility of the scaled orbit into an endpoint bound and a linear lower bound on recurrence order. |
| [CollatzOrderJump.lean](CollatzOrderJump.lean) | Proves the rational Berlekamp–Massey jump rule, extension with fixed coefficients and the consequences of an eventual half-length bound. |
| [CollatzRepeatOrder.lean](CollatzRepeatOrder.lean) | Converts an orbit repeat to a recurrence and proves the exact eventual order for trajectories entering the usual cycle. |
| [CollatzOrderDichotomy.lean](CollatzOrderDichotomy.lean) | Equates sublinear order with orbit repetition and characterizes low-order subsequences through later jumps. |
| [CollatzSpanBound.lean](CollatzSpanBound.lean) | Proves a dimension bound by integer elimination for vectors separated by linear forms. |
| [CollatzQuadratic.lean](CollatzQuadratic.lean) | Proves that a homogeneous Boolean identity on two coordinates of a linear system propagates after a quadratic number of tests. |
| [CollatzLinearContinuation.lean](CollatzLinearContinuation.lean) | Extends a finite recurrence to an infinite sequence obeying the two allowed ordinary Collatz corrections. |
| [CollatzBitRealize.lean](CollatzBitRealize.lean) | Removes a fixed multiplier from dyadic tests and proves the tests uniquely select the ordinary Collatz trajectory. |
| [CollatzIntegerRigidity.lean](CollatzIntegerRigidity.lean) | Identifies a legal recurrent continuation with the actual integer orbit via a small polynomial relation. |
| [CollatzOrderBounds.lean](CollatzOrderBounds.lean) | Certifies repetition from a single prefix, bounds both ends of the order range and proves a half-order point exists in each doubling interval. |
| [CollatzOrderExamples.lean](CollatzOrderExamples.lean) | Checks first entry and derives the exact eventual order for seed 27 under both rules. |
| [CollatzRankExample.lean](CollatzRankExample.lean) | Proves an exponential lower envelope and high recurrence order for finite Mersenne prefixes. |
| [CollatzSparseEvens.lean](CollatzSparseEvens.lean) | Expands the shifted orbit into a positive sum. Deduces superlogarithmic growth of the even count from an explicit Diophantine hypothesis. |
| [CollatzBalancedPairs.lean](CollatzBalancedPairs.lean) | Realizes a two-digit base-9/8 rule on both maps and proves uniqueness of sums of up to seven terms on an infinite path. |
| [CollatzGapLanguage.lean](CollatzGapLanguage.lean) | Counts visits on two-gap paths and paths admitted by the paired automaton. |
| [CollatzBalancedGaps.lean](CollatzBalancedGaps.lean) | Proves a linear seed bound in the multiplier band from one to two and a growing bound in widening bands, allowing repeated states. |
| [CollatzGapCorrection.lean](CollatzGapCorrection.lean) | Controls additive corrections using sparse visits and a product over distinct odd values. |
| [CollatzSeedBound.lean](CollatzSeedBound.lean) | Derives a finite seed inequality and uniform growth with the number of moderate multipliers. |
| [CollatzGapWeight.lean](CollatzGapWeight.lean) | Bounds the number of fast gap windows by weighted parity counting. |
| [CollatzGapOccupancy.lean](CollatzGapOccupancy.lean) | Removes restrictions on gap sizes by mapping long windows to smaller states. |
| [CollatzMinimumSeed.lean](CollatzMinimumSeed.lean) | Proves the equivalence with convergence and isolates the cycle and fast-growth cases. |
| [CollatzReturnDensity.lean](CollatzReturnDensity.lean) | Bounds the number of high odd counts at width $13m$ by $7883^m$ out of $8192^m$ residues. |
| [CollatzParityBudget.lean](CollatzParityBudget.lean) | Proves convergence of the one-unit parity-window rule and the equivalence between eventual agreement at every input and Collatz. |
| [CollatzNaturalApprox.lean](CollatzNaturalApprox.lean) | Proves parity refinement, the finite test, the five-cycle family and failure despite arbitrary finite agreement. |
| [CollatzThreeExit.lean](CollatzThreeExit.lean) | Separates exit from multiples of 3 from convergence on the remaining inputs. Proves rigidity under binary refinement. |
| [CollatzBoundedError.lean](CollatzBoundedError.lean) | Proves that sublinear error on a finite table is bounded and limits fixed-time multiplication along all trajectories. |
| [CollatzPowerPrefixes.lean](CollatzPowerPrefixes.lean) | Proves bounded gaps between occurrences of any fixed binary prefix, completes the equivalence, and derives Collatz from arbitrarily long runs of successful endpoint tests. |
| [CollatzReachableCut.lean](CollatzReachableCut.lean) | Narrows the conditional descent test using the original start, the residue modulo three, the deficit, and the resulting exponent bound. |
| [CollatzTiltedCarry.lean](CollatzTiltedCarry.lean) | Bounds the ordinary carry at a minimum of the 7/13 balance using a potential with thirteen initial values. |
| [CollatzTiltedWidth.lean](CollatzTiltedWidth.lean) | Bounds the record time and the binary width using the actual height and the inequality $100\cdot3^{41}\le99\cdot2^{65}$. |
| [CollatzTiltedRecord.lean](CollatzTiltedRecord.lean) | Recovers the rounded odd state and derives the necessary full-width surplus from a failed descent. |
| [CollatzTiltedFamily.lean](CollatzTiltedFamily.lean) | Proves the first three shortcuts, the parameter lift, and arbitrarily long prescribed odd runs even for $r\equiv13\pmod{24}$. |
| [CollatzTiltedDensity.lean](CollatzTiltedDensity.lean) | Computes an exact weighted sum over consecutive parameters and bounds the number of missed deadlines. |
| [CollatzTiltedChecks.lean](CollatzTiltedChecks.lean) | Checks the finite sparse-digit certificate in the Lean kernel. This step took about 94 seconds on the development machine. |
| [CollatzTiltedSparse.lean](CollatzTiltedSparse.lean) | Proves correctness and coverage of the certificate, including the two initial exceptions. |
| [CollatzTiltedDelay.lean](CollatzTiltedDelay.lean) | Forces a delay in every dyadic interval and shows that a failed descent on the certified family requires a record at time seven or later. |
| [CollatzAdaptiveProbe.lean](CollatzAdaptiveProbe.lean) | Recovers the current odd count of a live prefix from its Boolean return answers on finite continuations. |
| [CollatzAdaptiveSeparation.lean](CollatzAdaptiveSeparation.lean) | Calculates the exact power of two in the difference of two diagonal sums of four seeds. |
| [CollatzAdaptiveBranch.lean](CollatzAdaptiveBranch.lean) | Constructs an infinite branch, characterizes the visited nodes, and proves that all positive width misses are visited. |
| [CollatzAdaptiveMemory.lean](CollatzAdaptiveMemory.lean) | Distinguishes every pair of live prefixes by a bounded common extension and exhibits exponentially many necessary states. |
| [CollatzDigitEnvelope.lean](CollatzDigitEnvelope.lean) | Proves the sharp bound $T^k(a)+1\leq 3^s$ for $a<2^k$ with $s$ odd steps. Develops quotient bounds and width-extension cutoffs. |
| [CollatzWidthGrowth.lean](CollatzWidthGrowth.lean) | Counts parity weights and bounds the image of the $5m$-bit range. Derives width escape and polynomial-growth repetition bounds. |
| [CollatzOddMersenneBasics.lean](CollatzOddMersenneBasics.lean) | Proves exact early steps for odd-exponent Mersenne starts and a smaller-ancestor construction for exponents congruent to $5$ modulo $6$. |
| [CollatzMersenneGapTwo.lean](CollatzMersenneGapTwo.lean) | Joins an odd Mersenne exponent and its successor two steps after their respective crests, with equal total odd counts. |
| [CollatzMersenneObstacle.lean](CollatzMersenneObstacle.lean) | Proves early extremality for odd-exponent Mersenne starts and lower bounds on odd steps needed by a smaller source to join them. |
| [CollatzMersenneRigidity.lean](CollatzMersenneRigidity.lean) | Separates affine slopes and offsets in bounded post-crest windows. Shows when a collision forces equal suffix clocks and lifts to other exponent classes. |
| [CollatzMersenneClockGap.lean](CollatzMersenneClockGap.lean) | Reduces merger alignment to a finite comparison of powers of two and three. Proves a stronger test for meetings above the original start and verifies the separation factor 75 through clock 64. |
| [CollatzMersenneOddBudget.lean](CollatzMersenneOddBudget.lean) | Bounds growth while inputs stay at or above 63 and proves the 55% descent criterion for Mersenne starts. |
| [CollatzMersenneMerges.lean](CollatzMersenneMerges.lean) | Verifies explicit exponent progressions with exact Mersenne mergers and proves a fixed-gap-two horizon obstruction. |
| [CollatzMersenneAncestors.lean](CollatzMersenneAncestors.lean) | Lifts reverse parity words to obtain smaller ancestors. Certifies ancestor families and excludes smaller ancestors on specified classes. |
| [CollatzMersenneHard.lean](CollatzMersenneHard.lean) | Proves contracting returns and mergers for adjacent pairs and pairs of the form $(x,9x-1)$. Applies them to hard-family crests. |
| [CollatzMersenneHardLift.lean](CollatzMersenneHardLift.lean) | Connects the low bits of the normalized crest to the parameter $M$. Proves bit lifting, periodicity, and negative reference congruences. |
| [CollatzMersenneHardRealization.lean](CollatzMersenneHardRealization.lean) | Constructs whole parameter progressions that realize a prescribed number of hard-family returns followed by a merger. |
| [CollatzMersenneShadow.lean](CollatzMersenneShadow.lean) | Uses the negative fixed point and a negative cycle to separate the pair $(z,9z-1)$ within independent clock bounds. |
| [CollatzMersenneRationalShadow.lean](CollatzMersenneRationalShadow.lean) | Transfers separation of signed rational orbits to positive crests. Proves the bounded-window obstruction for every smaller Mersenne exponent. |
| [CollatzMersenneShadowExitEntry.lean](CollatzMersenneShadowExitEntry.lean) | Evaluates both endpoints and odd counts after a prescribed number of three-step negative-cycle blocks. |
| [CollatzMersenneAfterShadowRigidity.lean](CollatzMersenneAfterShadowRigidity.lean) | Gives a scale condition under which collisions of $(3^dA-1,A-10)$ force equal clocks and the exact difference in odd counts. |
| [CollatzMersenneShadowExit.lean](CollatzMersenneShadowExit.lean) | Realizes a second, exact halving delay in the hard family and verifies the ensuing odd-count deficit and merger obstruction. |
| [CollatzMersenneShells.lean](CollatzMersenneShells.lean) | Gives reusable merger formulas for specific valuations of $r+1$, including odd and even quotient cases. |
| [CollatzMersenneSecondary.lean](CollatzMersenneSecondary.lean) | Develops secondary merger certificates in deep valuation classes, including the class where $r+1$ has valuation 54. |
| [CollatzParityWords.lean](CollatzParityWords.lean) | Verifies explicit parity words for contracting returns, expanding returns, exits, and merger obstructions, including opposite terminal phases. |
| [CollatzRewriteBarrier.lean](CollatzRewriteBarrier.lean) | Proves obstructions with bounded odd-step budgets and checks ascent rewrites that certify smaller sources in specified classes. |
| [CollatzShadowTailTest.lean](CollatzShadowTailTest.lean) | Checks an opposite-phase witness, proves convergence equivalence for one unrestricted tail family, and verifies prefix realization and a ternary constraint for actual parameters. |

### Check the Lean proofs

Use Lean 4.29.0 and its bundled `Std` library. From the repository root, compile in dependency order into a temporary directory.

```sh
(
  set -e
  build_dir=$(mktemp -d)
  trap 'rm -rf -- "$build_dir"' EXIT
  export LEAN_PATH="$build_dir"

  for module in \
    CollatzDescent CollatzRunDescent CollatzBucketBounds CollatzCoalescence \
    CollatzCoefficient CollatzDigitEnvelope CollatzOddMersenneBasics \
    CollatzMersenneGapTwo CollatzMersenneObstacle CollatzMersenneRigidity \
    CollatzMersenneClockGap CollatzMersenneOddBudget CollatzSecondBlock \
    CollatzBalancedRecord CollatzCutObstruction CollatzUniversalReturn CollatzPowerPrefixes \
    CollatzReachableCut \
    CollatzMersenneAfterShadowRigidity CollatzMersenneMerges CollatzMersenneHard \
    CollatzMersenneHardLift CollatzMersenneHardRealization CollatzMersenneAncestors \
    CollatzTiltedCarry CollatzTiltedWidth CollatzTiltedRecord CollatzTiltedFamily \
    CollatzTiltedDensity CollatzTiltedChecks CollatzTiltedSparse CollatzTiltedDelay \
    CollatzAdaptiveProbe CollatzAdaptiveSeparation CollatzAdaptiveBranch CollatzAdaptiveMemory \
    CollatzParityWords CollatzRewriteBarrier CollatzMersenneShadow \
    CollatzMersenneShadowExitEntry CollatzMersenneShadowExit \
    CollatzMersenneRationalShadow CollatzMersenneSecondary CollatzMersenneShells \
    CollatzShadowTailTest CollatzWidthGrowth CollatzZeroTail CollatzTailControl \
    CollatzRosser CollatzUnitGuard CollatzDyadicGuard CollatzRegisterTable \
    CollatzSparseMachine CollatzIndependence CollatzTwoUnit CollatzReturnDensity \
    CollatzShortConjugacy CollatzPairedCollision CollatzTernaryHistory \
    CollatzHankelBox CollatzHankelGrowth CollatzRankExample \
    CollatzOrderJump CollatzRepeatOrder CollatzOrderDichotomy \
    CollatzSpanBound CollatzQuadratic CollatzLinearContinuation \
    CollatzBitRealize CollatzIntegerRigidity CollatzOrderBounds CollatzOrderExamples \
    CollatzSparseEvens CollatzBalancedPairs \
    CollatzGapLanguage CollatzGapCorrection CollatzSeedBound CollatzGapWeight \
    CollatzGapOccupancy CollatzBalancedGaps CollatzMinimumSeed \
    CollatzParityBudget CollatzNaturalApprox CollatzThreeExit CollatzBoundedError
  do
    lean -o "$build_dir/$module.olean" "$module.lean"
  done
)
```

## Exact-arithmetic experiments

A family certified by an affine identity applies to all lifts covered by that identity. A scan over a finite range checks that range.

### Second-block census

[CollatzSecondBlock.cpp](CollatzSecondBlock.cpp) counts ordered collisions after $k$ post-crest shortcuts and measures the following $k$ parities. The [saved CSV](CollatzSecondBlock.csv) covers both families through $k=28$. The `hard` rows sample the sparse family's parameter $n$. The `aligned` count includes the diagonal and counts collisions that are exact meetings. The `middle_energy` column measures collisions of the middle $k$ bits of $3^r$ before applying the shortcut map.

```sh
clang++ -O3 -std=c++17 CollatzSecondBlock.cpp -o /tmp/second-block
/tmp/second-block 1 28
```

The histogram uses 512 MiB at $k=28$. Use `1 15` for a quick check. [CollatzSecondBlockCheck.wls](CollatzSecondBlockCheck.wls) independently verifies every column through $k=12$ using the full exponents, modular powers and individual shortcut steps.

### Wolfram Language

Run scripts from the repository root with `WolframKernel -noinit -noprompt -script FILE.wls`. On macOS, if the kernel is absent from your path, use `/Applications/Wolfram.app/Contents/MacOS/WolframKernel`.

| File | Contents |
| --- | --- |
| [CollatzDescentExperiments.wls](CollatzDescentExperiments.wls) | Checks bit-bucket first drops subject to a step cap and refines affine descent certificates by parity. Accepts bounds such as `--bucket-max=8 --parity-depth=8` for a small run. |
| [CollatzSurvivorExperiments.wls](CollatzSurvivorExperiments.wls) | Counts survivors of fixed-width descent tests and constructs inverse examples with delayed first drops. |
| [CollatzMersenneExperiments.wls](CollatzMersenneExperiments.wls) | Searches exact exponent residues for synchronized mergers and scans a wider finite range of Mersenne exponent pairs. |
| [CollatzRewriteExperiments.wls](CollatzRewriteExperiments.wls) | Checks ternary lifts and smaller-source rewrites during the initial Mersenne ascent. |
| [CollatzMersenneTightening.wls](CollatzMersenneTightening.wls) | Audits merger coverage, bounded collision rigidity, reverse-word ancestors, and refined return and exit certificates in deep valuation classes. |
| [CollatzMersenneShadowExperiments.wls](CollatzMersenneShadowExperiments.wls) | Tests rational reference orbits and searches exact merger certificates in exponent valuation classes. |
| [CollatzMersenneHardFamilyExperiments.wls](CollatzMersenneHardFamilyExperiments.wls) | Lifts prescribed shrinking returns to parameter progressions and verifies the affine mergers and inverse costs. |
| [CollatzMersenneAfterShadowExperiments.wls](CollatzMersenneAfterShadowExperiments.wls) | Constructs and audits selected exits after a negative-cycle prefix, including a second halving delay. Loads and runs the hard-family audit first. |

### Python and data

The Python scripts use the standard library. For example, `python3 -B CollatzParityWords.py 2 -1` constructs a merger word for the pair $(x,9x-1)$.

| File | Contents |
| --- | --- |
| [CollatzParityWords.py](CollatzParityWords.py) | Constructs a dyadic refinement and two merging parity words for a pair of the form $(x,3^d x+c)$, optionally preserving a prescribed prefix. |
| [CollatzBalancedRecord.py](CollatzBalancedRecord.py) | Scans the odd states made by cutting low bits from powers of three and appending a one. Reproduce [the table](CollatzBalancedRecord.csv) with `python3 -B CollatzBalancedRecord.py --limit 4095 --jobs 4`. The scan includes candidate histories that cannot occur at the proposed starting exponent. |
| [CollatzTiltedFamily.py](CollatzTiltedFamily.py) | Scans the first $2^{20}$ parameters with `python3 -B CollatzTiltedFamily.py --bits 20` and compares the observed short-prefix counts to exact parity-word counts. |
| [CollatzTiltedSparse.py](CollatzTiltedSparse.py) | Run `python3 -B CollatzTiltedSparse.py` to verify the two three-bit families. Add `--weight 2 --family ones --audit-all` to replay every node of the two-bit certificate one step at a time. |
| [CollatzCrestClocks.py](CollatzCrestClocks.py) | Reproduces the clock bounds and longest common parity words, checks the logarithmic inequalities using rational arithmetic, and scans the 55% criterion. Run `python3 -B CollatzCrestClocks.py --budget-limit 10000` for the full range in the note. |
| [CollatzMersenneShadowSearch.py](CollatzMersenneShadowSearch.py) | Searches for modular mergers, secondary continuations, and nested or expanding return patterns after a rational reference prefix. Run it without arguments for its usage. |
| [CollatzMersenneShellSearch.py](CollatzMersenneShellSearch.py) | Lifts exact valuation classes, checks finite absorption bounds, and replays a fixed gap-two example. An optional integer argument sets a finite odd-exponent verification limit. |
| [CollatzOrderChecks.py](CollatzOrderChecks.py) | Computes exact rational recurrence orders with integer arithmetic, checks the first-entry formula and tests delayed failures of the Boolean constraint. |
| [CollatzGrowthChecks.py](CollatzGrowthChecks.py) | Checks the weighted and shifted identities on both machines, certifies Hankel ranks for seed 27 modulo 1009 and constructs all 4,096 words of 12 aligned gap pairs. |
| [CollatzNearbyChecks.py](CollatzNearbyChecks.py) | Run `python3 -B CollatzNearbyChecks.py` to reproduce both million-input scans and the first six predicted five-cycles. |
| [CollatzRefinementCertificates.csv](CollatzRefinementCertificates.csv) | Saved table of 810 refinement certificates with parameters, source and target values, parity words, and affine offsets. |
