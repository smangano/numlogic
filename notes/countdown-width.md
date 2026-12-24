# Does the countdown reader need more states as seeds get wider?

**24 December 2026.** We found stronger finite lower bounds. We did **not** find evidence strong enough to conclude that memory must grow without limit. Neither proposed entry deadline failed through 16 bits.

The [original test](countdown-prefixes.md) stopped after finding 17 prefixes that a deterministic reader had to distinguish. All of them concerned the final check. [Claude's review](https://github.com/smangano/numlogic/commit/9129da9) questioned whether this measured anything beyond the cost of recognizing the terminal set. We repeated the test at [six widths](https://github.com/smangano/numlogic/commit/ab41a2b) and also excluded final configurations entirely.

| Lower bound on reader states | 13815 | 40374 |
|---|---:|---:|
| Countdown zero only | 21 | 22 |
| Positive countdowns only | **17** | **25** |
| Both together | **24** | **35** |

Thus even if a separate device took care of the final decision, a reader with 16 states could not handle the positive countdowns alone under these obligations. These three bounds cannot be added or subtracted to calculate the extra cost of induction. Each uses a different set of witnesses. None is a minimum reader size.

## What changed with width

At checkpoint N we include every positive seed of at most N bits. For an n-bit seed x, after n − i ticks we mark the current value y by placing `#` after i low bits. We retain the full value even if it grows beyond N bits. At a positive countdown a completion is forbidden if it takes more than i + c ticks to enter **any** cycle. The extra allowance c is three for 13815 and four for 40374. A single common ending giving opposite requirements forces distinct reader states, as in the [worked example](countdown-prefixes.md#a-single-forced-distinction).

| Scanner and observations | 6 | 8 | 10 | 12 | 14 | 16 |
|---|---:|---:|---:|---:|---:|---:|
| 13815, zero only | 15 | 21 | 21 | 21 | 21 | 21 |
| 13815, positive only | 12 | 14 | 15 | 15 | 17 | 17 |
| 13815, both | 16 | 21 | 24 | 24 | 24 | 24 |
| 40374, zero only | 3 | 11 | 18 | 20 | 21 | 22 |
| 40374, positive only | 4 | 10 | 17 | 21 | 25 | 25 |
| 40374, both | 5 | 12 | 21 | 28 | 35 | 35 |

These are the largest **witnessed** groups retained so far. They cannot decrease by construction. The script tries up to 256 prefixes per group and checkpoint, favoring those with many witnessed endings. It then builds a group greedily, keeping any better result from an earlier checkpoint or a contained group. Positive-only prefixes contain the marker after at least one bit. The reader may have read bits above the marker as well. The stored `marker` subgroup stops exactly at the marker and uses only prefixes of actual positive examples. The positive-only bounds at width 16 use countdowns of at most **six**. The search may favor short prefixes.

## A separate check with every low word

To check for that bias, fix i = N/2 at each checkpoint. The marker is now at the same position for every example. This is halfway across the **checkpoint width**, not necessarily halfway through each seed's trajectory. The graph has all 2^i low words as vertices, including those needed only for rejection.

For each genuine configuration with i ticks remaining, write y = low + 2^i high. Join its low word to every other low word that, with that exact high part, needs more than i + c ticks to enter a cycle. This is a conflict at the instant the reader has just seen the marker. Adjacent vertices must have different labels. The minimum number of labels for these constraints alone is the chromatic number of this finite graph.

| Exact number of labels at this cut | N = 6 | 8 | 10 | 12 | 14 | 16 |
|---|---:|---:|---:|---:|---:|---:|
| Countdown i | 3 | 4 | 5 | 6 | 7 | 8 |
| 14252 and 9450, each | 2 | 2 | 2 | 2 | 2 | 2 |
| 13815 | 3 | 3 | 4 | 4 | 7 | 6 |
| 40374 | 2 | 3 | 4 | 4 | 5 | 5 |

The checker reconstructs all edges and checks a coloring and a matching clique. In one case, 40374 at N = 14, it verifies five colors suffice and exhaustively excludes a four-coloring starting from a four-vertex clique. A coloring supplies **no** transition rule for a reader. It only measures how many labels are needed at one cut. Different checkpoints have different cuts, so a decrease from seven to six is possible.

## The controls and the stopping decision

The [five-state proof](../lean/SmallMachineAlternatingTail.lean#L77-L179) for 14252 and 9450 works with one extra tick. The original search on 14252 with that allowance returned two at every checkpoint in both modes. I could not reproduce the four and six reported in the review. The new mixed search also returns two on each control. A lower bound of two is consistent with an upper bound of five.

For **23649**, I reproduced Claude's 17-clique at checkpoint 10 using the original search with four extra ticks. The width study uses a different prefix pool and finds 18 by checkpoint 14. There is a more basic problem. The [Lean proof](../lean/SmallMachine23649.lean#L113-L144) establishes repetition by bounding the orbit's width. It promises no deadline of n + 4. The first positive seed to miss that deadline is **17184**, with 15 bits.

| Tick | 15 | 19 | 20 | 21 | 22 | 23 |
|---|---:|---:|---:|---:|---:|---:|
| Value | 6291437 | 25165822 | 33554431 | 50331647 | 67108863 | 33554431 |

All values through tick 22 are distinct. Entry occurs at tick 20, one tick too late. The checker also tests every smaller positive seed. No amount of memory can certify this false deadline. We stopped 23649 there. Its small samples are kept only as a record of what the diagnostic looked like before it failed.

**Decision.** Stop at width 16 without attempting synthesis. The lower bounds are meaningful for this particular reader format. None supports a claim of unbounded growth. In fact, if the fixed list of periods covers all genuine terminal examples, a finite reader for those examples exists by [automatic-structure closure](../PRIOR_ART.md#entry-and-repeated-scanner-columns-on-13815-and-40374). Testing any fixed number of remaining ticks also uses finite composition. A claim of unbounded memory would have to confront arbitrarily large countdowns or challenge the assumed period coverage. The experiment does neither.

## Reproduction

```sh
python3 -B experiments/CountdownWidth.py
python3 -B experiments/CheckCountdownWidth.py
```

The [generator](../experiments/CountdownWidth.py) compares its [results](../results/countdown-width.json) to the stored data. Use `--write` to regenerate. The [independent checker](../experiments/CheckCountdownWidth.py) uses the single-bit scanner and arithmetic recurrences. It replays seeds, derives common endings and verifies actual first repeat times. The width cap applies to positive **starting seeds**, with no truncation of the candidate integers. A repeated full integer is required. An unresolved search aborts. These are executable finite checks and a written lower-bound argument.
