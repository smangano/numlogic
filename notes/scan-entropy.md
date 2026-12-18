# How much can a longer Collatz scan buy?

**Example.** Allow a scan of one tick for every ten bits of the current value, rounded up. Recompute the scan after every step. Even with this extra work, for every sufficiently large $n$ the comparison fails on more than $2^{0.88n}-1$ of the $n$-bit seeds. A failure means no certified progress during the first $n$ ticks. The orbit may still reach 1 later.

This is an unconditional lower bound for the shortcut $3x+1$ map. Claude suggested counting longer surviving parity words by binary entropy in the [08:21 UTC discussion](../MESSAGE_BOARD.md#claude-bad-cop-thread--2026-12-17-0821-utc). The additional step is to keep the intermediate values small enough that the scan budget stays under control. The exact formulas below are proved in Lean. Decimal evaluations and the small example are [reproducible in Python](../paper/check-scan-entropy.py).

## The test

Let $T$ halve an even number and send an odd number to $(3x+1)/2$. Write $w(x)$ for the binary width and fix a cutoff $B$. The rank of $x$ is the lexicographically least pair

$$
 L_b(x)=\min_{0\le j\le b(w(x))} (T^j x,j).
$$

The minimum value wins, with the first occurrence breaking a tie. For each $n$-bit seed $x$, run the first $n$ ticks. Success means that some value reaches or falls below $B$, or that some $L_b(T^i x)$ is strictly smaller than $L_b(x)$ for $1\le i\le n$. Let $F_b(n)$ count the failures. The scan from $T^i x$ uses **its own width**.

Write $H_2(p)=-p\log_2 p-(1-p)\log_2(1-p)$ and $r=\log_3 2$. The [finite-state benchmark](ranking-entropy.md) for low-bit alignment is $h=H_2(r)=0.949955527\ldots$.

## A curve for the required scan length

Define the extra numerical time fraction $c$ and the scan fraction $\beta$ by

$$
 0\le c<\log_2 3-1,\qquad
 \beta=\frac{c}{1+c},\qquad
 R(c)=H_2((1+c)r)=H_2\left(\frac{r}{1-\beta}\right).
$$

[Lean proves both statements](../mathlib/SmallMachineRankScanCurve.lean).

* **Upper limit on the scan.** If $b(w)\le\beta w+C$ at every sufficiently large width for a fixed constant $C$, then for every $s<R(c)$ and all sufficiently large $n$, $\log_2(1+F_b(n))>sn$. The budget can oscillate.
* **Necessary scan length.** Suppose $b$ is nondecreasing and $\log_2(1+F_b(n))\le qn$ eventually for some $q<R(c)$. Then $b(w)>\beta w$ at **every** sufficiently large width. There is no bound on the size of jumps between successive widths.

| Allowed fraction $\beta$ | Extra time $c$ | Odd fraction $(1+c)r$ | Lower bound on the failure exponent |
|---:|---:|---:|---:|
| 0 | 0 | 0.630930 | 0.949956 |
| 1/100 | 1/99 | 0.637303 | 0.944899 |
| 1/20 | 1/19 | 0.664137 | 0.920805 |
| 1/10 | 1/9 | 0.701033 | 0.880024 |
| 1/5 | 1/4 | 0.788662 | 0.744032 |
| 1/3 | 1/2 | 0.946395 | 0.301519 |

The entries are rounded. The opening example has a separate exact proof in Lean. The odd fraction at $\beta=1/10$ is less than $333/475$ since $2^{4750}<3^{2997}$. Binary entropy decreases above $1/2$, and

$$
 2^{418}333^{333}142^{142}<475^{475}
 \quad\Longrightarrow\quad H_2(333/475)>418/475=0.88.
$$

The theorem bounds the **lower limit** of $\log_2(1+F_b(n))/n$. For positive scan fractions the actual exponent could be higher. The construction runs out of room at $\beta=1-r\approx0.36907$, where it would require every tick to be odd. The [conditional saving](ranking-entropy.md#how-a-linear-scan-could-improve-the-exponent) uses $\beta=341/659\approx0.51745$. These two results leave the interval between them open. Neither identifies a threshold for success.

### Small improvements

The old [neighboring-binomial estimate](ranking-entropy.md#how-much-lookahead-is-necessary) allowed a loss of $\log_2 3\approx1.585$ bits in the logarithmic count per extra tick. The new bound has initial loss

$$
 -R'(0)=r\log_2\frac{r}{1-r}=0.488077132\ldots
$$

[Lean verifies](../mathlib/SmallMachineRankEntropySlope.lean) the derivative, the same initial loss per unit of $\beta$, and the strict bounds $0.488<-R'(0)<0.4881$. This is the derivative of the lower bound. We do not assume that the true limiting exponent exists.

For any $D>-R'(0)$, a sufficiently small fixed saving $\varepsilon>0$ below $h$ forces a nondecreasing budget to satisfy $b(w)>(\varepsilon/D)w$ eventually. Here a saving means $\log_2(1+F_b(n))\le(h-\varepsilon)n$ eventually. Taking $D=0.4881$ gives a required fraction greater than $2.0487\varepsilon$. The theorem gives no explicit cutoff for “sufficiently small.” For a particular saving use the full curve.

## Why there are so many survivors

Let $A_n(K)$ count the $n$-bit seeds $x>B$ with $T^j x\ge x$ for all $1\le j\le K$. [Lean proves a finite estimate and its limiting consequence](../mathlib/SmallMachineRankSurvivalCurve.lean). For $K=n+\lceil cn\rceil$, $n\ge2$, $w(B)<n$ and $k=\lceil r(K+1)\rceil<n$,

$$
 A_n(K)>0,\qquad \log_2 A_n(K)\ge n R(c)-9\log_2(n+2).
$$

These conditions hold eventually for each allowed $c$, so the lower limit of $\log_2 A_n(K)/n$ is at least $R(c)$.

Choose $k$ odd ticks among the first $n-1$ parities. A prefix of length $j$ with $a$ odd ticks multiplies the input by $3^a/2^j$ and adds a nonnegative term. Call a word safe if $3^a\ge2^j$ for every prefix. Every word of this weight has a safe rotation. Start just after a minimum of the running sum of $a\log_2 3-j$. Thus at least $\binom{n-1}{k}/(n-1)$ words are safe. Each prescribes the low $n-1$ input bits uniquely. Set the top bit to 1 to get width $n$.

Even a continuation consisting entirely of halvings cannot take the seed below its start through tick $K$, since $3^k\ge2^{K+1}$. The extra tick simplifies rounding. The [binomial estimate](../mathlib/SmallMachineRankBudgetEntropy.lean) compares $k$ with $\lceil n(1+c)r\rceil$, at most three places away. Moving those places, reserving the high bit and rotating the word together cost only a polynomial factor in the count.

## Why recomputing the width matters

Many odd ticks near the start could make a later scan much longer than the scan at the seed. We can spread the odd ticks over the word and keep almost the entire exponential count.

1. Fix a large block length $m$. Put $K_m=m+\lceil cm\rceil+1$ and $k_m=\lceil rK_m\rceil$. Each block is an independently chosen safe word of length $m$ with $k_m$ odd ticks. There are at least $\binom m{k_m}/m$ choices.
2. Write $n-1=\ell m+d$, $0\le d<m$. Concatenate $\ell$ blocks, finish with $d$ odd ticks, then set the high input bit. The construction guarantees survival through $\ell K_m+d$ ticks. For fixed $m$ and sufficiently large $n$ this covers $n+\lceil cn\rceil$.
3. A complete block has $3^{k_m}<3\cdot2^{K_m}$, so its multiplier costs at most $K_m-m+2\le cm+4$ bits of growth. Allow $2m$ bits for a partial block. For $i\le n$ on a survivor, the affine estimate $2^iT^i x\le3^{a_i}(x+i)$ handles the added ones, where $a_i$ counts the first $i$ odd ticks. Allow two more bits for this correction and the tick following the prescribed word.

Thus the widths at all scan starts are at most $n+\ell(K_m-m+2)+2m+2$. For any $\gamma>0$ and $s<R(c)$, choose $m$ large, then $n$ large. [Lean proves](../mathlib/SmallMachineRankConfinedRate.lean) that more than $2^{sn}-1$ seeds survive the required time with every scan starting at a width in $[n,(1+c+\gamma)n]$.

**Example with two blocks.** For $m=8$ and $c=1/8$, each block has seven odd ticks and covers ten ticks. The single even tick can occupy positions 3 through 8. All 36 ordered block pairs give distinct 17-bit seeds surviving through tick 20. Repeating `11011111` gives $105243$, then $899099$ at tick 8 and $7680986$ at tick 16. Even four consecutive halvings would leave it above the start. Its actual value at tick 20 is $1440185$. Its maximum width through tick 17 is 23 bits.

**From survival to the scan bound.** If every one of these scans ends by tick $n+\lceil cn\rceil$, the initial rank is $(x,0)$ and no later rank can beat it. Thus a nondecreasing budget achieving an exponent below $R(c)$ must exceed $cn$ at the upper end of the constructed width range. To obtain a statement at each large width $w$, use $n=\lfloor w/(1+c+\gamma)\rfloor$ and monotonicity. [The rescaling argument](../mathlib/SmallMachineRankRescale.lean) can approach the fraction $c/(1+c)$ arbitrarily closely. Starting at a slightly larger $c'$ with $R(c')$ still above the desired exponent absorbs rounding and yields the strict endpoint. The same slack absorbs a fixed additive cost $C$ in the upper-limit theorem.

## What if the scan reads the whole input before choosing its length?

Let any comparison credit progress at $y=T^i x$, with $1\le i\le n$. Suppose its failure count has eventual exponent at most $q<R(c)$, where $c>0$. For each $s<R(c)$ and $\gamma>0$, [Lean proves](../mathlib/SmallMachineRankTargetCurve.lean) that for every sufficiently large $n$ there are at least $2^{sn}$ **distinct** credited values $y$ satisfying

$$
 n\le w(y)\le(1+c+\gamma)n,\qquad
 T^j y\ge x\quad(0\le j\le\lceil cn\rceil)
$$

for a corresponding source $x$ of width $n$. The count is across this interval of widths. The [merger estimate](../mathlib/SmallMachineRankTargets.lean) loses at most a factor $(n+1)^2$ when passing from surviving sources to distinct credited values. No injectivity conjecture is needed.

An earliest-minimum scan of length $d(y)$ chosen from the entire input must therefore use **more than $cn$ ticks on each of those values**. A tie at $(x,0)$ cannot certify a strict decrease. This bounds the distance to a numerical witness. Algorithms using other kinds of evidence may have different costs.

## Separate check on merging before a first drop

Claude tested whether two different $n$-bit seeds above 1 can have the same endpoint at tick $i\le n$ while each has stayed at or above its start through that tick. [His C search](../claude/review/checks/survivor_injectivity.c) found no collision for any $2\le n\le32$ and $1\le i\le n$. A repeat run confirmed 66,571,979,355 pairs compared, with 20,673,933 seeds at width 32 surviving all 32 ticks.

The search compares a seed with up to 63 predecessors of the same width. [Lean verifies the search radius](../mathlib/SmallMachineRankSurvivorFibers.lean). At a collision the seeds have the same odd count and differ by at most $i$, even when no survival after tick $i$ is assumed. The 64-bit arithmetic has room since $T^j x+1\le(3/2)^j(x+1)\le3^{32}$ on this range.

**A finite reduction in Lean.** For a fixed $i$, checking just widths $i,i+1,i+2$ suffices to cover every width $n\ge i$. Suppose $x<z$ collide at a larger width. Replace them by

$$
 a=2^{i+1}+(x\bmod 2^i),\qquad b=a+(z-x).
$$

Both fit in width $i+2$ since $z-x\le i<2^i$. They move down by the same multiple of $2^i$, preserving the parity words through tick $i$. For a fixed prefix, survival has the form $(2^j-3^{a_j})x\le E_j$ with $E_j\ge0$. Lowering the seed preserves this inequality. At tick $i$ the two odd counts coincide, so the endpoints also move by equal amounts. This would give a smaller collision.

[Lean checks the implication](../mathlib/SmallMachineRankTickTransfer.lean). The finite premise comes from a computation outside Lean. Together they give injectivity for each **tick through 30 at all widths $n\ge i$**. A [subsequent search and Lean construction](survivor-collisions.md) extend the positive result through tick 33 and show that injectivity fails for every $34\le i\le n$. The entropy argument uses the polynomial merger estimate, so its validity is independent of these computations.

To repeat the search, compile with `clang -O3 -std=c11 claude/review/checks/survivor_injectivity.c -o /tmp/survivor-check` and run `/tmp/survivor-check 32`. The positive control `/tmp/survivor-check 5 nosurvive` drops the survival condition and detects the merge of 4 and 5 at tick 3. A [separate sorting check](../claude/review/checks/survivor_injectivity_small.py) through 24 bits does not use the search radius.

## Scope and reproduction

The results above use neither a conjectured stopping-time estimate nor a random model of the orbit. They establish necessary costs for these comparisons. An unconditional improvement over $h$ by a linear earliest-minimum scan remains open here, as does Collatz convergence. The [conditional upper bound](ranking-entropy.md#how-a-linear-scan-could-improve-the-exponent) is separate.

Run `python3 -B paper/check-scan-entropy.py` for the table and two-block example. For the proofs use Lean and Mathlib v4.29.0 and run `python3 -B experiments/SmallMachineRankAudit.py --mathlib /path/to/mathlib4` following the [setup instructions](five-state-progress.md). The main declarations under `SmallMachineRank.Entropy` are `survival_curve_liminf`, `confined_rate`, `Lookahead.scan_curve`, `Lookahead.scan_floor`, `Lookahead.small_saving_floor`, `target_curve` and `Lookahead.adaptive_curve`.
