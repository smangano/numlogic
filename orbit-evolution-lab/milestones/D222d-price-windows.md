# D2.22d · Three eight-step price tests remain open on 13820

**The combined rule produced no verified ceiling on the six public machines.** We can exclude every reader with at most three states on five machines. On 13820 only three transition tables survive, and only at eight ticks. They differ in a single transition. Each has a price that passes the finite checks. Its behavior on all inputs is unknown.

[Interactive Wolfram notebook](../wolfram/D222dWindows.nb) · [Walkthrough](../wolfram/README.md#available-now) · [Frozen protocol](https://github.com/smangano/numlogic/blob/1e398c20/orbit-evolution-lab/milestones/D222d-protocol.md) · [Evidence](../examples/d2/d222d/report.json) · [Lean checker](../lean/D222dWindow.lean)

## A comparison you can do by hand

A reader scans the binary digits of a value from right to left, starting in state 0. It charges for each digit according to its state **before** reading it, changes state and charges one final fee. Zero has no digits and costs the state-0 fee. On 13820, choose **reader 106**. Here is the price found on the finite samples.

| State | Read 0, next state | Charge on 0 | Read 1, next state | Charge on 1 | Final fee |
|---|---:|---:|---:|---:|---:|
| 0 | 1 | 38 | 1 | 2 | 9 |
| 1 | 0 | 22 | 2 | 2 | 0 |
| 2 | 1 | 28 | 0 | 2 | 10 |

Start at 3. Its binary digits are 11, so it costs $2+2+10=14$. A tick of the original machine changes the value. The reader always starts afresh to price it.

| Tick | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Value | 3 | 5 | 10 | 23 | 43 | 93 | 110 | 63 | 95 |
| Price | **14** | 26 | **80** | 56 | 74 | **80** | **80** | 21 | **50** |

The direct test fails because 50 exceeds 14. The combined test allows a rise up to the highest of the previous eight prices, so 50 passes here. Changing the charges cannot make this direct comparison work. Both 3 and 95 finish in state 2, and 95 uses every digit transition at least as often as 3, with five additional digits. The same argument works on the other two surviving readers.

To see why the window length matters, start at 4. Reader 106 gives the prices 62, 44, 38, 51, 15, 14, 26, 80, 56. At tick 7 the price 80 beats all seven earlier prices. At tick 8 the price 56 stays below the previous maximum of 80. The [notebook](../wolfram/D222dWindows.nb) lets you vary the charges, horizon and input.

## Search result

A *shape* specifies just the reader's transitions. For each shape we allowed **arbitrary positive integer digit charges and nonnegative integer end fees**, without a maximum. Numbering reachable states in order of first encounter, with zero before one, gives 1, 12 and 216 distinct shapes for one, two and three states. [An independent test](../tests/test_d222d.py) enumerates all labelled tables and quotients by renaming. An unused state can always be removed.

| Machine | Distinct starts | Count witnesses | Solver exclusions | Open shapes |
|---|---:|---:|---:|---:|
| 5022 | 11,283 | 6 | 223 | 0 |
| 13814 | 3,286 | 16 | 213 | 0 |
| 13820 | 15,890 | 12 | 214 | 3 |
| 28935 | 11,283 | 0 | 229 | 0 |
| 40338 | 3,286 | 13 | 216 | 0 |
| 40554 | 3,286 | 12 | 217 | 0 |
| **Total machine–reader pairs** | | **59** | **1,312** | **3** |

For the three remaining shapes, the direct test fails for all eight horizons, and the combined rule fails for horizons 1 through 7, even after changing all the prices. The three open shapes read a one by moving around the same cycle $0\to1\to2\to0$. A zero from state 0 or 2 goes to 1. **Only the destination on a zero from state 1 varies.** Reader IDs are zero-based. Within each state the digit charges are ordered zero then one.

| Reader | Destination in question | Example digit charges | Final fees |
|---|---:|---|---|
| 106 | 0 | 38, 2, 22, 2, 28, 2 | 9, 0, 10 |
| 115 | 1 | 64, 4, 36, 4, 56, 4 | 0, 33, 3 |
| 142 | 2 | 64, 4, 40, 4, 56, 4 | 3, 0, 7 |

These are example assignments. There may be others. Refuting a single assignment would still leave its shape to be checked with new weights. Conversely a proof for one assignment would establish the combined rule's advantage over both controls in this specific comparison. [13820 already has a proof of eventual repetition](../../lean/SmallMachine13820Cycles.lean). The unresolved question concerns the proof method.

## Why finite counterexamples can exclude infinitely many prices

Set $x_i=F^i(x)$. The combined rule requires the price at tick $m$ to be no larger than some earlier price for **every** start. Shifting the start by one tick shows that the largest price in a block of length $m$ cannot rise. Since each digit costs at least one, a price bound gives a width bound, so the orbit eventually repeats. Direct comparison with tick zero implies this combined test.

For any $m$ from 1 to 8 and any later tick $t\ge 8$, the combined rule therefore requires

$$P(x_t)\le\max_{0\le i<8} P(x_i).$$

This necessary condition lets us reject every horizon together. To handle end fees, include the terminal state in the count vector. We used two kinds of evidence.

1. **Counting.** Collect a few trajectories with a chosen endpoint on each. For each value in every initial block of eight, find an endpoint that finishes in the same reader state, uses every transition at least as often and has greater width. It is strictly dearer for every allowed price. Now take the most expensive endpoint across the collection. All eight early values on its own trajectory must be strictly cheaper, contradicting the displayed inequality. The matching endpoint can belong to a different trajectory. Of 59 such exclusions, 23 use multiple trajectories. See **Four samples** on 13814. The Lean lemma also permits weighted averages of endpoints.
2. **Simultaneous inequalities.** On an actual word the price is a linear expression in the unknown charges. One trajectory requires at least one of eight inequalities to hold. A finite list with no simultaneous solution over real charges at least one and fees at least zero excludes every permitted integer assignment. The [independent encoder](../oel/d222dsmt.py) recomputes all trajectories from their starts, subtracts counts, rebuilds SMT-LIB and uses a fresh solver context per reader. Search and replay both use Z3. The controls for the three remaining shapes use the actual horizon and either one or $m$ early terms.

The earlier width-only control also fails with the capacity floor in D2.22c. On each [published width example](../../claude/review/checks/oel-d222c/results-block.txt) the first eight widths fit a fixed capacity at least eight, and the width at tick 32 exceeds it. Apply the width rule repeatedly to see the contradiction.

## What survived longer tests

[The finder](../oel/d222dfind.py) retained the constraints when it added observations. The surviving counts in the run log were 152 after the first collection of small, structured and pseudo-random starts, 75 after adding prefixes completed to width records, 11 after restarting inside trajectories, and three after checking each sliding block. Checking only the first eight prices of an orbit can hide a later rebound. The last starts included repeated motifs and sparse changes. All three prices passed the replay of **4,081,590** local comparisons across 15,890 starts on 13820. Each start ran up to 128 ticks, with enough of a repeated cycle retained to include wraparound blocks. These comparisons overlap.

The [prefix search](../oel/d222dgraph.py) tracked differences in accumulated costs. On 13820 every input one is copied, so a future top one makes every earlier active digit count. At a common product state a larger difference in every coordinate suffices to represent a smaller one for finding failures. All three searches stopped at 131,072 admitted labels, counting different cost vectors separately. A [28-bit circuit search](../oel/d222dbits.py) returned unknown at the 30-second solver limit on each. Neither limit is a mathematical obstruction. No combination reached the stipulated all-input standard. **Stop this comparison.** D2.23 stays on hold. The rule was [proposed by Claude](https://github.com/smangano/numlogic/blob/dbb1215d/MESSAGE_BOARD.md#L27122-L27136), so this exercise could only establish a benchmark for a later invention test.

## Reproduction and trust boundary

From `orbit-evolution-lab` run

```sh
python3 -B -S d2.py price-window
python3 -B -S d2.py price-window --audit
python3 -B -S d2.py price-window --lean
python3 -B -S -m unittest discover -s tests -p 'test_d222d*.py'
```

The first command checks the pinned report, public tasks, reader coverage, count links and saved fits. **Use both replay commands.** The audit needs the Z3 executable. It checks the 1,312 exclusions, 45 controls and all three finite fits on the reconstructed start set. Lean 4.29.0 and leanchecker verify the generic argument, all 59 count exclusions, the six width witnesses and the three direct failures at tick eight. The other solver results are outside Lean. The inspection commands leave the [archived report](../examples/d2/d222d/report.json) unchanged.

For a separate run, use `python3 -B d2.py price-window --run` with the Python bindings for Z3 (originally 4.15.4) on a POSIX host. It prints fresh JSON to stdout. Models, solver cores, resource cutoffs and intermediate survivor counts can vary. The independent replay checks the archived evidence, without regenerating the search order or treating a timeout as an exclusion.

The [protocol and prior art](D222d-protocol.md#baseline) explain the fixed-weight verification result. The present comparison asks which prices to choose. Only the six public tables were used. The reserve stayed sealed and the search ran locally without paid services.
