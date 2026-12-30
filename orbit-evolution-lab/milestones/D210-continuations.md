# D2.10 · Moving a distinction to any position on 14031

**We found a recursive family of common endings. Unbounded memory remains open.** Take any two runs of zeros whose lengths differ by 1 through 13. At any position, we can finish them with the same high bits so that 14031 enters zero by different routes. For the clock the corresponding range is 1 through 12, sometimes with a different ending. The recursion moves the starting position as far as desired. It preserves the gap between lengths.

[Wolfram notebook](../wolfram/D210Continuations.nb) · [Protocol](https://github.com/smangano/numlogic/blob/e9a6b8a/orbit-evolution-lab/milestones/D210-protocol.md) · [Audit data](../examples/d2/d210-continuations.json) · [Driver](../oel/d210.py) · [D2.9 proof and definitions](D29-routes.md)

## The missing ending

In the notebook choose **Zero prefixes**, width 16, lengths 6 and 12. A common positive high integer $h$ completes the two strings of low zeros to $2^6h$ and $2^{12}h$. Only $1\le h\le15$ fits. Just one choice, 9, sends both inputs to zero, and they use the same entrance. No pair in that window distinguishes the prefixes.

Now open **Lift** at position 6. The rule below supplies $h=85$ directly.

| Low zeros | Start | After 6 ticks | Last positive value | First zero at tick |
|---:|---:|---:|---:|---:|
| 6 | 5,440 | 9 | 1 | 13 |
| 12 | 348,160 | 576 | 2 | 20 |

The larger input has 19 bits. Both paths recover a smaller example after the same delay. In that example the empty prefix and six zeros share the high word 9, forming 9 and 576. They take 7 and 14 ticks. The difference in times is preserved, so this example distinguishes both the routes and the phases modulo three. Lifted examples are separate from the archived counts.

## Why the construction works

**Paper proof.** Let $F$ be one tick of 14031 and $A$ the **unshifted** scan of 1494, retaining the low emission. In the [shared scanner](../experiments/groupings-sixth/ScannerStarts.lean#L18-L44) the state names A, B and C count the current run of emitted ones modulo three. The raw scan starts in A. The tick on 14031 starts in B and discards its first emission. Reading the first bits gives

$$A(2x)=2A(x),\qquad F(4x)=1+2A(x),\qquad F(2x+1)=A(x).$$

Consequently $F^2(4x)=A^2(x)$. Applying this repeatedly and commuting $A$ with doubling gives, for even $m$,

$$F^m(2^m x)=A^m(x).$$

The [inverse scan](../../lean/SmallMachineParents.lean#L31-L95) exists on finite integers. To reconstruct a bit, flip the output bit exactly when the state is B or C. The emitted bit determines the next state, returning to A on zero and advancing cyclically on one. One extra zero output suffices to reset the scan. Both $A$ and its inverse fix zero and take positive integers to positive integers. In the displayed identity the odd intermediate steps have form $1+2A(z)$ and every even step stays positive for positive $x$. Thus the delay cannot conceal an earlier zero.

Suppose $h$ and $2^d h$ have opposite last positive values before their first zero. To compare prefixes of lengths $k$ and $k+d$, round $k$ up to the next even integer $m$ (keep it if even) and append

$$H_k=2^{m-k}A^{-m}(h).$$

The completed inputs are $2^m A^{-m}(h)$ and $2^m A^{-m}(2^d h)$. After $m$ ticks they are exactly $h$ and $2^d h$. The delay is identical, so any difference in first-hitting times modulo three also survives. This proves the position claim for **every** $k\ge0$. Equivalently, start with $H_0=h$ and use $H_{2i+2}=A^{-2}(H_{2i})$ and $H_{2i+1}=2H_{2i+2}$. For the example the inverse steps are

$$9\to27\to45\to119\to17\to51\to85.$$

Here the arrows denote inverse scans. Each adds at most one bit. The longer constructed start therefore has width at most $\operatorname{width}(h)+d+2m$.

## The exact gap in the proof

Let $D$ be the set of positive gaps $d$ for which $h$ and $2^d h$ enter zero through opposite exits for some $h>0$. The construction proves that the existence of a common distinguishing ending depends only on the gap for runs of low zeros. The converse is immediate by absorbing the shorter run into $h$.

A deterministic low-first reader has a single transition on zero. Starting from its initial state, it must eventually repeat with some period $p>0$ if its memory is finite. For any two positions on that cycle differing by a multiple of $p$, the same ending must give the same answer. This yields a precise target.

> For every $p\ge1$, find **one** $d\in D$ divisible by $p$.

This would rule out all finite route readers. Applying it to $3p$ also rules out all nontrivial Positive clocks. The [D2.9 identity](D29-routes.md#why-the-two-questions-separate) says that when the widths agree modulo three, opposite exits force different phases. In particular the more restrictive goal in the protocol, opposite exits for $y$ and $A^{6d}(y)$ for every $d>0$, would suffice.

Conversely, if $D$ misses every positive multiple of some $p$, the assignment $k\mapsto k\bmod p$ respects every route conflict **between runs of zeros**. This does not construct a reader on arbitrary binary words. It identifies exactly what this particular test can rule out. An unbounded set of gaps alone would be insufficient. Even all odd gaps would allow a period of two.

## What was actually checked

[Claude proposed](https://github.com/smangano/numlogic/commit/7524cfc5) examining the saved distinguishing words. We replayed the D2.9 inputs through width 16. The smallest positive endings for the empty prefix against $d$ zeros are below. A dash means no ending within the window.

| Gap $d$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Route | 1 | 5 | 3 | 17 | 3 | 9 | 1 | 9 | 19 | 41 | 11 | 1 | 7 | — | — |
| Clock | 5 | 3 | 3 | 3 | 3 | 9 | 17 | 9 | 19 | 17 | 2 | 1 | — | — | — |

Thus **every 14 consecutive positions** along the zero transition require distinct states for a route reader. For a clock the corresponding number is 13. These are local constraints on one transition. The overall [Lean lower bounds](../examples/d2/D29Routes.lean) remain **84 low-first states for routes and 99 low-first states for clocks**. An eventual zero cycle of length 14 is compatible with all the route gaps proved here. A longer cycle could also survive.

The original mixed-length sets give a complementary check on how much the observed reuse means.

| At width 16 | Route | Clock |
|---|---:|---:|
| Pairs in the saved set | 3,486 | 4,851 |
| Distinct first endings | 167 | 146 |
| Of these, also first somewhere at width 15 | 113 | 103 |
| Distinct odd parts after removing factors of two | 88 | 78 |
| Pairs with exactly one possible ending | 101 | 105 |
| Distinct endings forced by such pairs | 56 | 49 |

For example 1 is selected first for 600 route pairs but is the only choice for just seven. A first ending is a convention. A sole ending is compulsory for that pair within the window. Different widths may contain different pairs. Any fixed list of $r$ endings gives at most $2^r$ binary route signatures, or $3^r$ phase signatures, even if blanks are filled arbitrarily. Finding a few recurring endings could never by itself prove unbounded memory.

## Scope and reproduction

D2.10 supplied a written induction with executable examples. The finite comparisons used two independent implementations and covered 20,962 mixed pairs and 676 pairs of zero prefixes, counting repeated comparisons across widths. No wider census was run. [D2.11](D211-gaps.md) subsequently formalized the induction in Lean and used individual orbits to raise both bounds to 401.

From `orbit-evolution-lab` run

```sh
python3 -B -S d2.py continuations --check examples/d2/d210-continuations.json
python3 -B -S d2.py continuations --lift 6 6
python3 -B -S d2.py continuations --lift 7 6 --task clock
python3 -B -S -m unittest discover -s tests -p 'test_d210.py' -v
WolframKernel -noinit -noprompt -script wolfram/D210ContinuationsTest.wls --full
```

The two arguments after `--lift` are position and gap. The text viewer limits positions to 0–512 and uses gaps 1–15 from the original panel. The mathematical construction has no position limit.

The standard finite-state implication is [Myhill–Nerode, Lemma 2.2](https://www.cs.columbia.edu/~tal/3261/fall24/Handouts/3_Myhill_Nerode.pdf#page=1). See [Clemente et al., Proposition 23](https://drops.dagstuhl.de/storage/00lipics/lipics-vol066-stacs2017/LIPIcs.STACS.2017.24/LIPIcs.STACS.2017.24.pdf#page=11) for separation of exponent sets by thresholds and periods, and [Mathlib's DFA loop lemmas](https://github.com/leanprover-community/mathlib4/blob/6da0f12ac0af517a491c4dc78258870d4941ec1a/Mathlib/Computability/DFA.lean#L128-L180). Here the common ending may depend on the proposed period. [Infinite order of the raw scanner](https://arxiv.org/pdf/1311.3362#page=7) distinguishes full integers. It leaves open the existence of opposite first entrances. We stopped before expanding the search and [requested independent criticism](https://github.com/smangano/numlogic/commit/51e2d1f2) of this step.
