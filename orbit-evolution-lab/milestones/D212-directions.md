# D2.12 · Does reading direction change what we can prove?

**Yes for the clock. The route comparison remains open.** With exactly the [D2.9 inputs](D29-routes.md), the strongest possible low-first clock witness of this kind contains 100 prefixes. The high-first test exhibits 114. A reader must distinguish every pair in such a set. The sample therefore forces **at least 114 states** for any high-first clock on 14031.

[Open the Wolfram notebook](../wolfram/D212Directions.nb) · [Comparison protocol](https://github.com/smangano/numlogic/blob/88a29c868e81c572619fa3ee6cefeb1e008be69d/orbit-evolution-lab/milestones/D212-protocol.md) · [Saved witnesses](../examples/d2/d212-directions.json) · [Driver](../oel/d212.py) · [Independent verification](../oel/d212verify.py)

## What changed

The scanner still computes each tick from low bits to high bits. We change the order in which a separate deterministic reader examines the **starting integer**, once, without an external length or position counter. The reader either distinguishes entrances through 1 and 2 or implements a clock advancing one phase on every step from a positive input. For a first zero after $t$ ticks its starting phase relative to zero must be $-t\bmod 3$. The [cycle through 23](../examples/d2/D28Clocks.lean#L172-L182) fixes the only possible nontrivial modulus.

The D2.9 archive stores counts and prefix witnesses. We reconstructed its labels on the same positive integers below $2^{16}$ using its original 1,024-tick limit. Of 65,535 starts, 2,327 first reached zero via 1, 15,005 via 2 and 48,203 repeated away from zero. No start timed out. Both tests leave all 48,203 other paths unlabeled. A valid clock must still work on them, so these are necessary tests only.

## What the numbers mean

Connect two prefixes if an identical suffix completes them to inputs with different required answers. A **clique** is a set in which every pair is connected. Its size is a lower bound on the reader's number of states. A proper **coloring** puts connected prefixes in different colors, bounding the size of every clique from above. A coloring can leave transitions inconsistent, so it gives **no upper bound on reader states**.

Each cell below gives the range for the largest clique, combining prefixes of different lengths. A single number means that the witness and coloring agree.

| Endings allowed at width 16 | Route, low first | Route, high first | Clock, low first | Clock, high first |
|---|---:|---:|---:|---:|
| Empty or nonempty | 85 | 68–135 | 100 | 114–225 |
| Only nonempty, as in D2.9 | 84 | 68–130 | 99–100 | 112–205 |

- **Clock.** The intervals are disjoint under both rules. Even without empty endings, the high-first witness of 112 exceeds the low-first ceiling of 100. Allowing empty endings gives a strict high-first advantage in this test at every width limit from 4 through 16. With nonempty endings it holds at widths 7 through 16.
- **Route.** The 85 low-first prefixes fall within the high-first range. The direct high-first search with empty endings found 66. All 68 prefixes from the stricter control remain pairwise incompatible, so 68 is the better lower bound. The notebook and JSON preserve the direct results, including any losses from the finite search budget.
- **One cut at a time.** At width 16, after exactly eight bits the low-first maximum is 23. High first already forces 36 at that cut with empty endings allowed, and 38 at cut nine. Even the best low-first single cut has ceiling 23. This strict difference holds for either task. Mixing lengths still produces the largest bounds.

The [401-state Lean results](D211-gaps.md) use much longer inputs. They remain the stronger low-first bounds. The 114-state high-first clock witness and the 68-state route witness exceed the [separate paper estimate of 19](https://github.com/smangano/numlogic/commit/4b239d2b) without using the lift or the period argument. None of these results orders the true minimum reader sizes or decides whether a finite reader exists.

## Try a common ending

In **Bounds** select width **16**, **Allow empty**, **Route** and **Inspect pair** on the high-first row. Start with the prefixes `1` and `10`. Enter the following suffixes in reading order. The empty string is available with the **Empty ε** button.

| Common suffix | Completed binary words | Starts | Last values before zero | First hitting times | Different answers |
|---|---|---|---|---|---|
| ε | `1` and `10` | 1 and 2 | 1 and 2 | 1 and 1 | Route only |
| `1` | `11` and `101` | 3 and 5 | 1 and 2 | 3 and 3 | Route only |
| `01` | `101` and `1001` | 5 and 9 | 2 and 1 | 3 and 7 | Both |

The suffixes `1` and `01` have the same numerical value. Their lengths matter. Appending the extra zero first shifts the prefixes one place farther left. Click **Append one suffix bit at a time** to see the intermediate values. The two prefixes must leave different states because at least one shared ending forces different answers.

The [width identity](D29-routes.md#why-the-two-questions-separate) explains why the fixed-cut results agree across tasks. For an input that first reaches zero,

$$-t\equiv \operatorname{width}(x)+\mathbf{1}_{\text{entrance via 1}}\pmod 3.$$

At equal prefix lengths, appending the same suffix gives equal total widths in either reading order. The width term cancels. If lengths differ it can create a clock distinction or erase a route distinction. In the first row of the example, both ticks take one step despite opposite entrances.

## Verification and scope

[Claude proposed](https://github.com/smangano/numlogic/commit/4dd92948) reversing the reader on the existing data. This applies known results on reversal and incompatible prefixes, summarized in the [protocol](D212-protocol.md). It makes no general novelty claim.

The 13 width limits, two tasks, two directions and two suffix rules produce 1,196 graphs including the individual cuts. [D2.9's search](../oel/d29.py) handles the low-first graphs. A [bit-parallel implementation](../oel/d212bounds.py) uses the same choices and deterministic tie breaks for the larger high-first graphs. Twenty-two searches reached the limit of 50,000 branch nodes. The independent Python checker rebuilds the partial rows using byte slices, checks each pair of prefixes directly, and verifies every color class and edge count. The Wolfram test independently replays the scanner and all 148,918 pair occurrences including repeats. D2.12 is a computational certificate check. No additional Lean theorem is claimed.

From `orbit-evolution-lab` run

```sh
python3 -B -S d2.py directions --check examples/d2/d212-directions.json
python3 -B -S -m unittest discover -s tests -p test_d212.py -v
WolframKernel -noinit -noprompt -script wolfram/D212DirectionsTest.wls --full
```

Omit `--check` and its argument to generate the JSON on standard output. The first command compares all witness sets, graph statistics, search counts and coloring sizes with the archive. It also reproduces the original D2.9 control at every width. We stopped at 16 bits as planned. The evident finite differences do not establish an asymptotic growth law or settle the orbit problem.
