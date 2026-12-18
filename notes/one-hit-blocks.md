# One converging seed per block

**Written argument for review, 17 December 2026.** We have a stronger necessary consequence of a Collatz counterexample. Proving that the consequence is impossible remains open. The probability bound behind the longer runs is [a separate written proof](early-block-mergers.md). The Lean checks cover deterministic steps only.

## 1. The change in the target

Let $X=2^n$ and $I\subseteq[X,2X)$ be any interval of consecutive integers of length at least $X/n^{0.12}$. An aligned block of length $H$ starts at a multiple of $H$. Count only complete blocks in $I$. Fast means a visit to 1 by **ordinary** step $8n$. A nonconverging seed never visits 1.

For $H=2^{\lfloor\sqrt n\rfloor}$ we previously obtained a positive fraction of nearly full fast blocks. The following conclusions are stronger.

* **A positive fraction of the blocks are completely fast.** In each block counted here all the members even have the same first visit time.
* **If Collatz fails, a positive fraction of the blocks are completely nonconverging.** This holds for every such $I$ at all sufficiently large widths, with constants that may depend on a counterexample.
* Consequently, to prove Collatz it suffices to find **one** sequence of widths tending to infinity and **one** such interval at each chosen width where all but a vanishing fraction of the blocks contain **at least one** converging seed. No common deadline is required. The sequence of widths can be arbitrarily sparse.

This applies with any fixed $C>0$ in $H=2^{\lfloor C\sqrt n\rfloor}$. The fraction guaranteed may become very small as $C$ grows. The conclusion concerns whole blocks, including the atypical low-bit patterns missed by an average over a random block member.

**Longer runs.** The argument below also gives an absolute $\gamma>0$ such that every sufficiently large $I$ as above contains a run of at least $X^\gamma$ consecutive fast seeds with one common first visit time. If there is a counterexample, some $\gamma'>0$ gives a run of at least $X^{\gamma'}$ consecutive nonconverging seeds in every such $I$. Neither exponent is claimed to be practically large. This supplies another sufficient condition for convergence. It would be enough to show along a sequence of these intervals that the longest consecutive run with no certified converging seed, counting both ends, is $X^{o(1)}$ or smaller.

None of these criteria gives an estimate on how often the required hits actually occur.

## 2. A block that survives adding every high part

With $q\ge0$ arbitrary, consider these 16 consecutive numbers, indexed by $i=0,\ldots,15$,

$$
 x_i=831152+2^{22}q+i.
$$

After 22 shortcuts each path has taken 10 odd shortcuts and reached

$$
 T^{22}(x_i)=11702+59049q.
$$

The term $59049=3^{10}$ is the common slope in the unused high bits. At $q=1$, the block is $5{,}025{,}456$ through $5{,}025{,}471$, and its members all reach 70,751 after 32 ordinary steps and visit 1 at step 113. [Lean checks the whole family and this visit](../lean/CollatzBlockAnchors.lean) in `aligned_sixteen` and `sixteen_visit`.

For general $q$ the common endpoint is a new integer. If it never reaches 1 then no member of this block reaches 1. The size of the synchronized family and the fate of the shared endpoint are separate questions.

## 3. Supplying good and bad seeds on every low-bit pattern

We use the following uniform statement for a label $F$ on $I$. There are $\eta,c>0$ such that, for each $t\le\eta n$ and **every** residue $r\bmod 2^t$, a fraction at least $c$ of the integers of that residue in $I$ have label $F$. The statement holds also on intervals of length at least $X/(2n^{0.12})$ by the strict exponent margin in the [rotation proof](inverse-rotation.md#4-how-large-a-denominator-can-be-guaranteed). We can take $\eta<1/3$ throughout.

**Fast label.** This is the [simultaneous high and low bit argument](inverse-blocks.md#4-fixing-high-and-low-bits-together). It uses Mazur's positive-density theorem with deadline $10.46\ln x$ and the all-shifts synchronization estimate. The extra time up to $8n$ pays for the prescribed prefix and the change in scale.

**Nonconvergence label under a counterexample.** A hypothetical counterexample has a nonconverging odd iterate whose next shortcut is prime to 3. By [Mazur's fixed-target theorem](../paper/mazur-audit/README.md#what-the-two-statements-count), the predecessors of that next iterate have positive lower density below every sufficiently large cutoff. Every one of them is nonconverging. Here is why this gives the same uniform statement for the nonconvergence label.

1. Double seeds from below $X$ into $[X,2X)$. Discard a sufficiently small fixed lower fraction of the range first, so multiplicity is bounded. Doubling preserves nonconvergence. This gives a fixed positive mass in each dyadic range.
2. Repeat the [rotation argument](inverse-rotation.md#2-transporting-a-deadline-by-a-rotation). For each good comparison the two meetings imply equivalence of convergence for $x$ and the rescaled triple $y$. Thus nonconvergence transfers at every good rotation. The proof by a translated grid applies without the waiting period for the deadline. This gives positive mass in every interval on the indicated scale.
3. For $x=r+2^t u$, after $t$ shortcuts the endpoint is $y=b+3^p u$, with $p$ and $b$ fixed by the low bits and $0\le b<3^p$. Fill the consecutive gaps with the integers $y+j$ for $0\le j<3^p$. They tile an interval whose relative length is comparable to $|I|/X$ and whose dyadic exponents are comparable to $n$. A largest dyadic piece gets a fixed positive fraction of nonconverging seeds by step 2 and the exponent margin. For each $j$, $y$ runs along an odd stride. The [all-shifts estimate](../paper/synchronization-audit/README.md) at $\lfloor n/3\rfloor$ ticks bounds failure to merge with $y+j$ by $O(\sqrt{(1+t)/n})$ plus an exponentially small remainder from the last incomplete period. Average over $j$ and choose $\eta$ small enough to retain a positive fraction. If $y+j$ never hits 1 and the paths merge, neither does $x$, since a path that has hit 1 stays on the trivial cycle.

The very same transfer works for the label of **ever visiting a fixed target** $v>0$ prime to 3. Take the synchronization horizon in the rotation proof to be $\lfloor n/2\rfloor$. This still costs $O(n^{-1/2})$ for bounded shifts and keeps the compared starts above $v$ until merger. The short prefix and the comparisons in step 3 stay above $v$ as well. Doubling a seed that will hit $v$ preserves that property. We use this variant in Section 6.

## 4. Selecting whole blocks without assuming independence

Here is the quantitative statement for either the fast or the nonconvergence label from Section 3, with the latter conditional on a counterexample. There exist $c_1,c_2,\beta>0$ such that for all large $n$ and $1\le k\le\beta n$, the fraction of complete aligned blocks of length $H=2^k$ in $I$ lying wholly in the label is at least

$$
             c_1\exp[-c_2(1+k^2/n)].                         \tag{1}
$$

**Proof.** Put $t=\lfloor\eta n\rfloor$. Take $\beta$ sufficiently small that $t\ge C_0 k$ in the [early merger bound](early-block-mergers.md#1-claim-and-motivation). Choose the aligned residue zero modulo $2^k$ in that bound. A fraction at least $\exp[-C_1(1+k^2/t)]$ of its $2^{t-k}$ extensions modulo $2^t$ synchronize the whole block by tick $t$. Bounded small $k$ can be handled by taking a fixed larger block and restricting to its initial segment, losing at most a fixed factor in the count of extensions.

Each extension selects a row of block starts. All rows have $|I|/2^t+O(1)$ starts when we restrict to the interval of possible complete-block starts, up to the additional length loss $H/2^t\le1$. This shorter interval still has at least $X/(2n^{0.12})$ terms. Apply Section 3 **separately to each successful row**. In each, at least a fraction $c$ of those starts have the desired label. This step works even if the successful rows are exponentially rare among all rows.

A synchronized start with the label passes it to every member. The endpoint and odd count agree at tick $t$. Since starts are at least $2^n$ and $t<n$, there has been no earlier visit to 1. All subsequent ordinary visit times coincide, including the possibility of no visits. The same holds for the fixed target $v$ at large $n$. As there are $|I|/H+O(1)$ complete blocks, division gives (1).

For $k=\lfloor C\sqrt n\rfloor$ the right side is a positive constant. For $k=\lfloor\beta n\rfloor$, it may be tiny, but is strictly positive. The latter proves the run assertions with any fixed smaller exponent, for example $\gamma=\beta/2$. The $\beta$ for the two labels may differ.

**Separate route at the original scale.** For $k=\lfloor C\sqrt n\rfloor$ alone, [rStation 374, Theorem 2, equation (2)](https://rstation.ai/problems/collatz/papers/374) would suffice in place of our early merger proof. For a randomly translated block of length $2H$ it bounds the probability of failure by $\operatorname{erf}(64(k+1)/\sqrt{t})+o(1)$, strictly below one in the limit. Apply Section 3 on its successful residues. An arbitrary start in aligned block $j$ covers all of aligned block $j+1$ within the $2H$ terms. Charge at most $H$ starts to each successor, omitting the two boundary blocks and reserving the last successor. [Lean checks this finite counting step](../lean/CollatzBlockAnchors.lean). This route uses the stated asymptotic of an unreviewed manuscript. Our proof in Section 4 uses the audited pair estimate and a different lower-bound argument.

## 5. How the deadline enters

The one-hit criterion proves eventual convergence if its premise can be established. For clarity, a further input relates this to the original $8n$ question in the reverse direction. Let $h_1$ denote the natural density of seeds reaching 1. Use the following **additional hypothesis** from [Leen's fixed-target clock law](https://doi.org/10.5281/zenodo.23252395), as stated and applied to octaves in [rStation 322, equation (5) and surrounding discussion](https://rstation.ai/problems/collatz/papers/322). The fraction hitting 1 by $5n$ shortcuts tends to $h_1$. The normal law gives this because its center is $n/(1-(\log_2 3)/2)<5n$ and its scale is $O(\sqrt n)$. We read the downstream statement and did not independently verify the primary preprint or formalize this input.

If $x\ge2^n$ hits 1 in $j\le5n$ shortcuts including $p$ odd shortcuts, then $2^j\ge3^p x$. Thus $j+p\le5n+4n/\log_2 3<8n$. The fast fraction is sandwiched between the $5n$ shortcut fraction and the eventual fraction, so it also tends to $h_1$. With the [block mixing bound](inverse-blocks.md#1-how-much-coverage-is-enough), the fraction of aligned blocks in $[X,2X)$ having fast proportion at least $1-n^{-1/8}$ tends to $h_1$ for $k=\lfloor\sqrt n\rfloor$. Indeed for a block fraction $p$, the mean of $|p-\mathbf1_{\{p\ge1-n^{-1/8}\}}|$ is at most $n^{-1/8}+n^{1/8}\mathbb E[p(1-p)]$.

Hence under this extra clock input the one-hit criterion, full convergence, and almost every original block being nearly full by the deadline are equivalent. Sections 1–4 do not use this input.

## 6. A test of what the argument still misses

Use **the actual Collatz rule** and ask about visiting 5 or 85. The two sets of predecessors are disjoint. From 5 the path goes to 8, 4, 2 and 1, while 85 goes to 128 and then through powers of two. Neither can visit the other. Lean checks this for arbitrary visit times in [`incompatible_targets`](../lean/CollatzBlockAnchors.lean).

Both targets are prime to 3. Sections 3–4 therefore give, in every sufficiently long interval considered here, runs of length at least $X^\delta$ visiting 5 and other such runs visiting 85, for some $\delta>0$. The latter runs entirely avoid 5. **All of these seeds reach 1.** This is an example of coexistence of large blocks with opposite answers to a target question, even with exact inverse edges and no change in the machine.

The missing argument would have to exploit something specific to reaching the cycle through 1. Increasing the size of synchronized blocks alone cannot explain why all the other possible fates disappear.
