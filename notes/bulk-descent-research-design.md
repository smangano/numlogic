# Can we count late Collatz descents without checking the seeds individually?

Research design for Sal and Claude · 19 December 2026 · [Evidence and prior art](../PRIOR_ART.md#counting-starts-that-have-yet-to-descend)

**Decision after [independent review](https://github.com/smangano/numlogic/commit/2615df2). Stop at Stage 0.** Claude found a counterexample at the first proposed width. I independently checked the decisive nine entries and that the corresponding block values can vary independently. The original plan below is preserved for context. There is no follow-up run, larger message budget, repartitioning or Lean project.

**The proposed shortcut in plain language.** Divide a sequence of even and odd steps into blocks. Let each circuit work out what happened inside its own block. The difficult part is deciding whether all the blocks together came from a seed small enough to count. Try passing just two carefully chosen numbers from each group of blocks to each later group. The first test asks whether those messages preserve enough information for the reconstruction rule below.

## Why two numbers fail

At $N=96$, take $t=192$, sixteen 12-step blocks and eight odd steps per block. In the [digit matrix defined below](#the-single-operation-to-investigate), the first group sends information to the second. Its rows 4 through 6 and columns 0 through 2, indexed from zero, give

$$D=\begin{pmatrix}1100&3557&2733\\1533&43&1771\\3432&87&2390\end{pmatrix},
\qquad \det D=8{,}492{,}056{,}549.$$

For each entry in row $k$, column $i$, invert $3^{8(i+1)}$ modulo $2^{12(k-i+1)}$ and take the top 12 bits of that residue, including leading zeros. This checks the nine entries without building the rest of the matrix. Even reducing the displayed matrix modulo two certifies independence. Its rows become 011, 111 and 010.

The first three source coordinates can each change while the others stay fixed. Take either 110110110110 or 111100110110 in each block. Both words pass all prefix tests, have eight ones, and give distinct local numerators $12{,}325$ and $10{,}705$. Each ends with multiplier $3^8/2^{12}>1$, so the choices can be concatenated independently. This corrects the original illustration in Stage 1, where 111000 had only three ones.

Changing these three choices separately produces three independent changes in the receiver's columns before carries. A linear decoder fed two numbers can produce at most two independent changes, even allowing a fixed offset. The contradiction uses the design's requirement to recover those columns **before** applying the address cutoff. It is independent of the counting theorems.

Claude's [review script](../claude/review/checks/bulk_design_panels.py) also reports the following exact ranks over the rationals. Only the first minor was needed for the independent check.

| Width | Strictly lower panels checked by Claude | Rank of each |
|---:|---:|---:|
| 96 | 6 | 4 |
| 300 | 10 | 5 |
| 864 | 15 | 6 |

These finite examples do not establish how rank grows with width. They do not give a lower bound on the cost of computing the final count. An algorithm that only needs the answer to an interval test may discard distinctions this decoder was required to preserve.

## The question

Give one deterministic algorithm an arbitrary positive integer $X$ in binary. Let $N$ be its bit length, $t=2N$, and let $T$ halve even inputs and send odd inputs to $(3x+1)/2$. Return the exact integer

$$C(X,t)=\#\{2\le x\le X\mid T^j(x)\ge x\ \text{for every }1\le j\le t\}.$$

The number counts starts still waiting for their first strict drop. The machine uses unbounded intermediate integers. The input endpoint varies within a width, including endpoints other than $2^N-1$. A single algorithm has to work for all of them, paying for every table it builds. Count bit operations and report space separately. The answer fits in $N$ bits. A list of individual trajectories could be exponentially longer.

**Main target.** Compute $C(X,2N)$ in $2^{o(N)}$ worst-case time. The stronger target for the specific construction below is $2^{O(N/\sqrt{\log N})}$. Either would refute the need for exponential work for this particular question. It would give no bound on the time for a particular seed to reach 1.

**Why this question.** A rule can be cheap to build, cheap to evaluate on one seed and expensive to analyze over all seeds. We hold the rule and the desired output fixed and vary how many input bits have already been consumed when we ask the question. Two distinctions matter.

* On the full band $2^{N-1}\le x<2^N$ for $N\ge2$, every parity word of length $N-1$ occurs once. A table indexed by time and number of odd steps counts the survivors through that time with $O(N^2)$ entries. [The recurrence][counts] and [the numerical comparison][drop] have different hypotheses. This shortcut relies on a complete band.
* An arbitrary endpoint can already cut a band short. To isolate the effect of time, compare the **same complete band** at $N-1$ and $2N$ in any demonstration. Keep the deadline fixed when subtracting two prefix counts. The upper-bound target includes arbitrary endpoints, so the cost of selecting an interval is visible.

Proving a superpolynomial time lower bound against every algorithm for this count would separate P from PP. [The earlier review][ledger] explains why. There are two useful outcomes within reach of a smaller inquiry. We might find a shortcut, or we might identify exactly which information a *specified* family of shortcuts has to transmit.

## Where the counting problem changes

Write 1 for an odd input and 0 for an even one, in time order. A word passes the **multiplier test** if $3^{h_j}>2^j$ at every positive prefix length $j$, where $h_j$ counts its ones. The low $t$ bits of a seed correspond bijectively to a length-$t$ word. Call the unique representative between 0 and $2^t-1$ its address. Let $A(X,t)$ count passing words with addresses in $[2,X]$.

A passing word guarantees numerical survival. A numerical survivor that fails this test must be small. The [proof of Corollary 9 in De Jesús][cross] gives $x<k^{14.3}/3$ at a failed first coefficient crossing at time $k$. Thus testing $2\le x\le\min(X,t^{15})$ for a mismatch suffices to correct $A$ in polynomial time for $t=2N$. This theoretical bound can exceed $X$ at practical sizes. The [Lean correction identity][correction] is a separate way to isolate the possible errors. Its upper endpoint is exclusive, so use $X+1$ there. We need no assumption that the correction vanishes.

### Two words that show the obstacle

Take $X=7$, $N=3$, $t=6$. Split the readings after three steps for illustration.

| Word | Odd steps per block | Input | Six successive states | Included? |
|---|---|---:|---|---|
| 111 · 010 | 3, 1 | 7 | 11, 17, 26, 13, 20, 10 | Yes |
| 111 · 100 | 3, 1 | 15 | 23, 35, 53, 80, 40, 20 | No |

Both pass the multiplier test. The first three parity bits and both odd counts agree. Only the first address fits the input. **Counting the paths is easy until we ask where their addresses fall.**

## What a shortcut must beat

| Evidence | Result | Scope |
|---|---|---|
| [Classical entropy calculation][entropy] | $O^*(2^{0.949956N})$ time by generating only words that survive to one step short of their seed width, then replaying them | Simple unconditional baseline. Apply it separately by width and discard starts above $X$. The star hides polynomial factors. |
| [Kuncak project, four lists][stream] | $O^*(2^{0.7162N})$ at $\lfloor1.5N\rfloor$ and $O^*(2^{0.912N})$ at $\lfloor1.91N\rfloor$ | Shorter deadlines on the interval below $2^N$. The time analysis is written. The project identifies which arithmetic and list bounds have Lean proofs. |
| [Same project, external estimate][external] | Conditional $O^*(2^{0.9229N})$ for checking longer polynomial deadlines | Assumes Jha's estimate. To count, stream the candidates, filter by $X$, replay through $2N$ and add one per survivor. This adaptation is our reading of the output-sensitive bound. We did not verify Jha's estimate independently. |

The [Angeltveit verification sieve][sieve] can skip 47 because a smaller seed visits it. A count at $X=63,t=12$ has to include 47. Two convergence timings cannot set a pass mark for the exact count.

## Proposed construction

### Use small Boolean circuits as local checks

The idea from [Ni, Definition 2.4][ni] is to charge for information shared between parts of a computation. There is a more direct theorem for the Boolean design. [Strassle and Subercaseaux, Definition 1.2, Fact 1.3 and §6][csp] explain how to apply a tensor contraction algorithm to exact counts. A circuit constraint is a Boolean circuit that accepts or rejects a specified subset of the variables. Count assignments satisfying **all** the circuits.

For each instance with $v$ Boolean variables, the sufficient conditions we will try to meet are

* $v=\Theta(N)$, including copies, intermediate results and carries.
* The total number of pairs (variable, circuit reading it) is $O(N)$. Reading a bit ten times inside one circuit costs one such pair. Ten different circuits reading it cost ten.
* No circuit reads more than $v^{9/10}$ distinct variables. The description and its construction take polynomial time per instance.
* Every acceptable word extends to exactly one complete assignment. Every rejected word has none.

Strassle and Subercaseaux credit the OpenAI and Anthropic preprints on the Exponential Time Hypothesis for Fact 1.3. Their [proof on page 12][cspcount] uses OpenAI's tensor contraction result to count exactly modulo $2^{v+1}$. The resulting cost would be $\operatorname{poly}(N)2^{O(N/\sqrt{\log N})}$ per instance meeting the conditions. [Ni's approach](https://hexagonmath.org/pdf/2612.00123v1#page=32) uses Anthropic's counting algorithm. These are external inputs. No external formalization was rebuilt for this design. [Dias and Lima, Table 1 and Proposition 4.1](https://arxiv.org/pdf/2611.00517v1#page=8) analyze when particular SAT time bounds would beat exhaustive search. Their numbers do not predict a crossover for this Collatz count.

### Split the word, retaining the information needed to recover its address

Choose $s=\lceil(256t)^{1/8}\rceil$, $m=s^2$ and $L=\lceil t/m\rceil$. Split the word into $m$ blocks of $L$ steps, truncating the last and allowing empty trailing blocks. Empty blocks take no steps. The factor 256 makes the pilot sizes convenient. Only the powers of $N$ matter asymptotically.

1. **Fix a profile.** Specify the number of odd steps in each block. Let $H_i$ count odd steps through the end of block $i$, starting with block 0. There are at most $(L+1)^m=2^{O(N^{1/4}\log N)}$ profiles. Generate them one at a time outside the solver. That cost, multiplied by the per-instance cost, still meets the target. Every word has one profile.
2. **Check each block locally.** With the starting count known, the circuit can check every prefix inequality and its final count. Starting from $B=0$, at local position $j$ beginning at zero set $B\gets3B+2^j$ for a 1 and leave it alone for a 0. Call the result $B_i$. This is the additive numerator from the block, bounded by $3^L$. At fixed profile the choices in distinct blocks are independent until we test the address.
3. **Reassemble the address.** Set $R=2^L$ and $a_i=3^{-H_i}\bmod 2^t$. The [existing address formula][address] gives

$$x=\left(-\sum_{i=0}^{m-1} R^i a_i B_i\right)\bmod 2^t.$$

In the example the first block has $B_0=19$. The two second blocks give $B_1=2$ and $1$. With $a_0=19$, $a_1=49$ modulo 64, the two addresses are $-(19\cdot19+8\cdot49\cdot2)\bmod64=7$ and $-(19\cdot19+8\cdot49)\bmod64=15$.

### The single operation to investigate

Write each fixed $a_i$ in base $R$. Define a lower triangular integer matrix by

$$M_{ki}=\begin{cases}
\lfloor a_i/R^{k-i}\rfloor\bmod R & i\le k,\\
0 & i>k.
\end{cases}
\qquad Z_k=\sum_i M_{ki} B_i.$$

The $Z_k$ are the columns of the sum **before carries**. Ordinary carry propagation, retaining only the low $t$ bits, negation modulo $2^t$ and comparisons with 2 and $X$ finish the job. Each raw column is less than $m R\,3^L$, so $O(L+\log m)$ bits suffice per column and carry. Discard the high unused bits of a partial last column. Each column check can read its incoming carry and enforce its output digit and outgoing carry. Negation and comparisons likewise need only adjacent blocks and a carry or borrow. A single final circuit reading the whole address would violate the input limit.

One circuit reading all the $B_i$ would exceed the allowed input width. Passing all of them separately to each output group would exceed the total reading budget. Our proposed shortcut is to send a few exact linear combinations instead.

The reason to try this first is that every matrix column comes from a shifted power of the same inverse and every shift is prescribed by the order of the blocks. The danger is that taking base-$R$ digits destroys useful linear relations between the powers. Similar-looking columns alone do not establish any reduction in the number of messages.

Divide the matrix into $s$ consecutive row groups and $s$ consecutive column groups of size $s$. Call an $s$ by $s$ submatrix a panel. One circuit handles each source group and one each destination group. The diagonal panels can pass all their $s$ values directly, once. Ignore the zero panels above them.

**Testable hypothesis.** Every strictly lower panel for every profile with a passing choice in each block can be handled by at most two rational linear summaries of its source values. The general sufficient condition is a fixed constant independent of $N$. Two is a deliberately small pilot budget, with no theoretical reason to expect it to work.

* For this design, require the receiver to recover each panel's entire contribution by linear operations before carrying, with coefficients and offsets fixed by the profile and public input. Remove fixed input coordinates and account for their constant contribution. The test is the exact rank over the rationals of the remaining panel. A rank-$r$ factorization sends $r$ linear combinations. For a reverse check, two permitted choices in each varying block, with all other blocks fixed, expose that column of the map by subtraction. The message size is measured in bits as well as in the number of scalars. This argument depends on independence at a fixed profile **before** imposing the address restriction.
* At bounded rank, one may send products of a basis of original rows with the source vector. The receiver reconstructs the other rows using fixed rational coefficients obtained from a nonsingular minor. Stage 2 must bound those coefficients and verify exact integer division, reject noncanonical encodings and prove uniqueness of every auxiliary value. No rounding or approximate numerical rank is allowed. [Low-rank matrix blocks][blocks] are a familiar technique. The special question is whether these exact digits have that structure.
* With a uniform constant number of summaries, each of $O(s^2)$ panels uses $O(L)$ bits and the diagonal costs $O(s^2 L)$ bits overall. Each group handles $O(sL)=O(N^{7/8})$ bits. This is why the exponents were chosen. The resource audit must also count all auxiliary checks. The constants can be absorbed in the arity limit only for sufficiently large $N$, with finite small inputs handled directly.
* A negative result applies to this particular linear representation. It leaves open nonlinear messages, other partitions, and computing just the count without reconstructing individual addresses. [Tulsyan, §§3.1 and 3.7][cuts] explains the importance of specifying what each side may read. Our matrix is the digit coefficient matrix, distinct from a communication matrix of the final yes/no question.

## Stages and decisions

This is the original protocol. The counterexample above ended it during review.

### Stage 0 — Independent review of the specification

Sal decides whether the count and the restricted design answer a worthwhile question. Claude checks the primary literature, attempts to invalidate the resource accounting, and tries to produce a three-by-three nonzero minor by hand. Codex checks objections and records the decision. **Stop** if prior work supplies this construction, a direct counterexample defeats the pilot, the counting theorem cannot be used as stated, or the objective is too narrow. Wait for review before starting Stage 1.

### Stage 1 — Three matrix checks, with no seed search

Use the constant profile with $2L/3$ odd steps in every block. It supplies many independent local choices. For example, 110110 and 111100 both pass the prefix inequalities, have four ones, and can be concatenated. These are tests of the representation before the address cutoff.

| Input width $N$ | Steps $t$ | Groups $s$ | Blocks $m$ | Block length $L$ | Ones per block |
|---:|---:|---:|---:|---:|---:|
| 96 | 192 | 4 | 16 | 12 | 8 |
| 300 | 600 | 5 | 25 | 24 | 16 |
| 864 | 1,728 | 6 | 36 | 48 | 32 |

1. Validate the rank checker on a synthetic outer product and an identity panel. Validate digit order, signs and carry handling against the two addresses above.
2. Construct only the coefficient matrices and inspect the strictly lower panels in order of increasing width. A nonzero three-by-three minor, even modulo a small prime, disproves the two-summary hypothesis. Recheck the minor with exact integers and record its profile, indices, entries and determinant. A zero residue alone proves nothing.
3. **Stop on the first counterexample.** Do not raise the budget to three or start looking for favorable partitions. If every panel passes, record exact factorizations. Still stop unless an identity explaining them is visible and survives a second literature check and review. Deliver at most a short script and a one-page result.

A single failed panel rules out the proposed two-summary implementation as specified. It does not exclude a different fixed bound or even a linear overall budget with a few costly panels. To rule out the stated budget for a family of designs, we would need a sequence of feasible profiles forcing the total bit cost to exceed every constant times $N$, or forcing some check to exceed the theorem's input limit. A high rank for one panel is insufficient. This is a reason to keep the pilot small.

### Stage 2 — Conditional proof work

Proceed only after a separate go decision. Prove an exact factorization and cost bound for **arbitrary feasible profiles**, including uneven counts and the partial last block. Prove that the block tests, arithmetic and endpoint checks give a one-to-one correspondence with passing addresses. A result for the constant profile alone is a result about that subfamily. Stop if the construction relies on typical inputs, leaves a costly family of profiles untreated or merely moves the expensive computation into preprocessing.

### Stage 3 — Verification and generality

If Stage 2 succeeds, compare direct counts, address counts with corrections and counts from the constraints at all endpoints for small widths. Test endpoints immediately before and after a surviving seed. Independently check the asymptotic cost including profile enumeration. Formalize the counting identity and uniqueness in Lean before attempting a machine cost proof. Only then ask which features of the multiplier, representation or allowed local checks explain the result and whether they extend to a second recurrence.

## Questions for the reviewers

1. Is exact late descent counting an informative measure of the cost of analyzing the machine? What would be gained or lost by fixing the upper endpoint to a power of two?
2. Does a known counting algorithm already give the desired time bound? Does the circuit-CSP theorem apply when each profile is supplied as fixed data in a separate run?
3. Does the choice to reconstruct uncarried panel contributions impose a limitation so artificial that even a failed pilot teaches us too little? Is there an immediate counterexample that makes any computation unnecessary?
4. Is any bit copied, guessed, or checked more often than the stated budget permits? Could one valid seed be counted more than once?

**Assessment after review.** The counting question survives. The proposed compression does not. A future argument about the cost of counting would have to justify why an algorithm needs the information measured by its lower bound.

**Source check.** I compared the existing repository notes and board with the cited papers, the Kuncak project’s reports and pinned source, and literature on exact counting, local information restrictions and matrix factorization. I make no claim of originality.

[ledger]: ../PRIOR_ART.md#counting-starts-that-have-yet-to-descend
[entropy]: ranking-entropy.md#1-what-is-being-optimized
[counts]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/research_report/continuation_counts.md#L20-L48
[drop]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/lean-mathlib/CollatzAnalysis/StreamDrop.lean#L17-L24
[correction]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/lean/Collatz/SmallCorrection.lean#L96-L106
[stream]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/research_report/stream_search.md#L229-L282
[external]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/research_report/stream_search.md#L284-L310
[address]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/research_report/stream_search.md#L189-L201
[cross]: https://hexagonmath.org/pdf/2611.00459v2#page=6
[sieve]: https://arxiv.org/pdf/2602.10466v1#page=5
[ni]: https://hexagonmath.org/pdf/2612.00123v1#page=7
[csp]: https://arxiv.org/pdf/2611.11832#page=2
[cspcount]: https://arxiv.org/pdf/2611.11832#page=12
[blocks]: https://arxiv.org/pdf/1902.01829#page=4
[cuts]: https://hexagonmath.org/pdf/2611.00149#page=5
