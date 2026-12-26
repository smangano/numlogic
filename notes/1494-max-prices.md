# On 1494, two prices can fit any finite sample of successful periods

**The minimum number of components in the corrected test is two.** The maximum of two additive prices passes, and a third component can change which price wins without improving the conclusion. Neither example gives a uniform bound on the duration of Q, the repeating pattern of width changes `SGG SGG SGGG SGGG SGGG`.

The price counts how far the word is from a chosen length. A larger sample may require a larger constant.

## Two exact solutions

As in the [one-period test](1494-prices.md), let $n=|w|$ be the length of the column word. A successful period sends $w$ to $M(w)=\Psi^{21}(w)$ and **always adds three letters**. The [reader](../lean/SmallMachine1494PriceBarrier.lean) charges one item per letter and one final item. The charge may ignore the reader's memory. Only the maximum of the component scores needs a lower bound.

Use these two prices, with the components listed in the order used in the replay.

$$
P_2(w)=\frac{\max(103-n,0)}{3},\qquad
P_3(w)=\frac{\max(145-2n,103-n,0)}{3}.
$$

For instance, the first component of $P_3$ charges $-2/3$ per letter and $145/3$ at the end. Every charge fits inside the original $[-50,50]$ box. The zero component makes both prices nonnegative on **all** words. It also has zero cost on each of the four loop families. The steeper component wins below length 42 and ties the other affine component at 42.

| Source length | Image length | $P_2$ before → after | $P_3$ before → after |
|---:|---:|---:|---:|
| 13 | 16 | 30 → 29 | 119/3 → 113/3 |
| 97 | 100 | 2 → 1 | 2 → 1 |
| 100 | 103 | 1 → 0 | 1 → 0 |
| 103 | 106 | 0 → 0 | 0 → 0 |

The table gives the scores conditional on a successful period at each length. Its rows need not be successive steps of a single input. The last row occurs for the actual integer $13576\cdot2^{89}$.

## What was checked

The [exact replay](../experiments/SmallMachine1494MaxPrices.py) evaluates explicit rational weights directly on [Claude's reader items](../claude/review/checks/q-prices/verify.py). It checks the inequalities in [the mixed-integer program](../claude/review/checks/q-prices/tropical.py) without asking an optimizer to find the weights. At each source, a maximizing component must beat **every** destination component by at least one. Component zero certifies the first short period. The loop bases are 4032, 960, 1301 and 13576.

| Starting data | Distinct words passing once | Distinct words passing twice | Distinct transitions, including all restarts |
|---|---:|---:|---:|
| All column words of actual inputs through 31 bits | 803 | 12 | 808 |
| [11,034 sampled inputs of 40–97 bits](../claude/review/checks/structure-1494/qrows-two-periods.txt) | 5,540 | 2,126 | 6,574 |
| [Two earlier logs](1494-prices.md#how-the-examples-were-found), including abstract rule words | — | — | 222 |

The wider file records at least 36 matching ticks. Each period advances 18 ticks, but the guard checks agreement strictly before tick 20. Two guarded periods therefore require at least 38 matching ticks. Exactly 6,707 inputs last 37 ticks. All are valid for the first test. The remaining 4,327 pass twice. The replay checks the first mismatch on the integer machine and all 16,330 successful period occurrences on these inputs, up to nine per input.

The union has **7,517 distinct transitions** after accounting for overlap. The largest source length is 100. Both prices pass every transition with minimum drop one. For $P_3$ the first component wins 869 times including ties and the second wins the other 6,648 times. [Claude's exact cancellation certificates](../claude/review/checks/q-prices/README.md) already rule out a single additive price on subsets of these same constraints. This gives the minimum for this finite test.

## What Lean proves

1. [The additive reader computes both formulas](../lean/SmallMachine1494MaxPrices.lean) using integer numerators. For any finite sample, take $C$ at least three above its largest source length and replace 103 by $C$ and 145 by $C+42$. Both scores drop by at least three in numerator units on every successful sampled period. This general statement allows charges to grow with the sample. The fixed coefficient box was checked for the specific $C=103$ only.
2. [Claude's family of inputs](../lean/SmallMachine1494LongPeriod.lean) $13576\cdot2^m$, for every $m\ge21$, has width $m+14$ and completes a period. The low zeros create an initial column of A's. Reading the same fourteen remaining bits preserves agreement on the first 21 letters, enough to check the guard. For each $C\ge42$ this supplies a real failure at length $C$, where both scores stay zero.
3. In fact, **any integer price depending only on length** and bounded below fails somewhere, even if tested only on actual inputs. Each length $n\ge35$ occurs, forcing $f(n+3)<f(n)$. Following these inequalities from 35 would give an infinite descent. The inequalities may come from different inputs. The argument leaves the behavior of each individual orbit open.

Counting components alone therefore cannot reveal a growing cost on finite samples if the cutoff can change freely. The case of a fixed maximum using the actual letters, reader bit or gaps at unbounded widths remains open. Stop the finite fitting test here. Any proposed continuation needs to explain how it prevents the fitted cutoff from passing.

## Replay

```sh
python3 -B claude/review/checks/q-prices/verify.py
python3 -B experiments/SmallMachine1494MaxPrices.py
python3 -B tools/lake_roots.py --check
lake build --wfail
lake env leanchecker SmallMachine1494LongPeriod SmallMachine1494MaxPrices
lake env lean experiments/Replay1494MaxPrices.lean
```

The counts are Python checks. The general formulas, input family and impossibility for length alone are kernel-checked. The [Lean replay](../experiments/Replay1494MaxPrices.lean) also checks the charge box, the margin through length 100 and the 103-bit example. See [prior work and scope](../PRIOR_ART.md#conditional-prices-for-one-period-of-q-on-1494).
