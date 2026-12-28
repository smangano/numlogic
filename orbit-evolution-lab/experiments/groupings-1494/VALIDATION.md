# Validation on unrelated machines and synthetic graphs

[Revised protocol](PROTOCOL.md) · [Claude’s review](https://github.com/smangano/numlogic/blob/6072f47/MESSAGE_BOARD.md#L24098) · [Recorded results](validation.json) · [Replay driver](validate.py)

**28 December 2026. Passed on the controls below.** This is a check of the scoring, proof and comparison machinery. No evolutionary population or 1494 pilot ran. The 91 records stayed sealed. There was no one-bit query or SAT calibration.

## What changed after review

1. Compare readers under the same **total** memory cap. Report the minimized cost of the supplied observation and the additional states separately. The difference measures how much larger the minimized joint reader is.
2. Keep the transient allowance $K$ for ranking. The [eligibility test](../../oel/grouping_policy.py) has no input for $K$. Only a strictly lower rate than both direct controls or an independently verified exclusion clear of the full control archive can qualify for review. Incomplete comparisons fail closed. The test cannot open the benchmark.
3. The deterministic control keeps up to **three branches per memory interval**. Parents alternate turns and share one budget. A synthetic fork makes the greedy choice lead to a dead end. The wider beam reaches the better descendant and preserves the other branches in its comparison archive.

## Arithmetic checks

Each fixed scanner received 16 attempts, including the initial move partition. The validation used the controls’ own move alphabets, including zero. Each winner's graph was built from the actual scanner, checked against an independent integer calculation for inputs 0–4,095, then checked in Lean for every width. The arithmetic descriptions below are independent test oracles. The Lean theorems refer directly to scanner codes.

| Control | Fixed states | Additional | Total | Distinct readers | Vertices / edges | Coverage rows | Initial → final rate | Final $K$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 7998 · halve, rounding down | 3 | 0 | 3 | 4 | 2 / 3 | 8 | 0 → 0 | 0 |
| 21566 · add one | 3 | 4 | 7 | 8 | 5 / 6 | 30 | 1 → 1/3 | 5/3 |
| 23346 · keep alternate ones in each run from the low end, then drop the low bit | 4 | 0 | 4 | 5 | 3 / 5 | 11 | 0 → 0 | 0 |

### What the increment result means

Starting at zero, two increases in width really occur in succession. The initial grouping therefore has a loop that allows an increase at every tick. Four more reader states reduce the worst cycle of the graph to one bit gained in three ticks. Lean proves, for every input $x$ and time $t$ of this scanner,

$$
3\big(w(F^t(x))-w(x)\big)\le t+5.
$$

The result also shows the limitation of a finite grouping. One graph cycle uses three transitions witnessed by $2\to3$, $3\to4$ and $5\to6$. Its third edge starts at 5 even though the second step ended at 4. Those two inputs share a label. The actual increment recurrence has width growing logarithmically, so its long-run rate is zero. Graph optimality leaves a gap even on this simple control.

## What was verified

- [Graph tests](../../tests/test_grouping_graph.py) compare the exact dynamic program with independent enumeration of all simple paths and cycles. They agree on **2,782 cases**, covering every total directed graph with one to three vertices and every assignment of the two test gains −3 and +2. A separate test admits both adjacent pairs of a three-move word while rejecting the whole word.
- [Reader](../../tests/test_grouping_reader.py), [product](../../tests/test_grouping_product.py) and [policy](../../tests/test_grouping_policy.py) tests cover state renaming, invalid high zeros with valid continuations, drops and trimming, extra and missing edges, an overstated move, a false potential, budgets, duplicate proposals and the release conditions.
- The [forward product](../../oel/grouping_product.py) remembers the reader state at the last emitted one. The independent [Lean checker](../../../lean/OELCoverage.lean) uses consistent guesses about whether the entire remaining output is zero. [Indexed lookup](../../../lean/OELCoverageIndex.lean) follows one branch of a balanced tree. A successful lookup proves the original membership and credit condition even if the tree was constructed incorrectly.
- [Exact move verification](../../../lean/OELGroupingMoves.lean) checks a sufficient scanner condition. If the final one and flush disappear, the preceding output bit must be one. Scanner 23346 exercises this case. Unsupported scanners are rejected. [Path composition](../../../lean/OELGrouping.lean) proves the potential bound at every tick and rules out words with no graph path. The [generated submissions](../../oel/grouping_replay.py) also prove that every submitted edge has a concrete witness. The reported rate is attained on the finite graph as checked separately in Python.

## Replay

From the repository root, with Python 3.10 or newer and the pinned Lean toolchain installed, run

~~~sh
python3 -B orbit-evolution-lab/experiments/groupings-1494/validate.py
~~~

The driver copies an explicit list of files into two fresh directories. The Python workers run without site packages, with different hash seeds and no repository on their import path. The earlier hand-written reader is outside the export. Both runs must pass all 25 tests, reproduce the saved JSON and emit byte-identical Lean submissions. The driver compiles from source with warnings treated as errors and replays the three new modules and generated proofs through `leanchecker`. The six generated bound and edge-realization theorems use only `propext` and `Quot.sound`.

These small controls do not measure the cost of replaying a 4,096-row table. The clean copies test reproducibility. They are not a security sandbox. The separate pilot would still need frozen code and budgets, an isolated execution environment, the target-specific checks and authorization to run.
