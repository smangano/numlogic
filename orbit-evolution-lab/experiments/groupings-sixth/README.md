# Checking the 1/6 graph for machine 1494

[Graph upper bound](GraphUpper.lean) · [Matching witnesses](GraphLower.lean) ·
[Three longest exclusions](covers/) · [What remains conditional](Conditional.lean)

There are two different proof obligations in
[the earlier SAT and paper argument, §6](../../../notes/1494-speed.md#6-forbidden-patterns-the-ceiling-from-above).

1. How fast can a string of width changes grow if it avoids the 91
   [released words](../groupings-audit/records.csv) and GGGG?
2. Which of those exclusions hold on the **actual scanner**, for every
   starting input above the stated threshold?

Lean certifies the full answer to the first question. For the second, this
pilot tests the three longest records alongside six already checked. The
historical list is public. This is a formalization and feasibility check.

## Feasibility decision

Both checks passed. Each had a 30-minute budget, run in parallel on the
Mac Studio. From the start of the pilot at 02:44:36 UTC on 29 December
2026 the graph and matching witnesses took under seven minutes to develop
and check. The three exclusions finished kernel replay after 10 minutes
32 seconds. With the core Lake modules already built, separate replays
took about 17 seconds for the graph and 135 seconds for the exclusions.

The result supports a separate, time-limited attempt on the other 82
records. The largest layer here belongs to the second-longest word.
We cannot assume the shorter words all have cheaper proofs.
The pilot stopped after the three specified cases.

## Full move graph

A G adds one bit of width. An S loses two. Count gain in sixths of a
bit and subtract one unit for each tick. Thus G costs 5 and S refunds
13. For a path of length $t$ and net gain $g$, the total cost is $6g-t$.

| What Lean checks | Result |
|---|---|
| [Upper certificate](GraphUpper.lean) | Every permitted word has $6g-t\le 41$. |
| [Rate witness](GraphLower.lean) | The graph permits repeating SGG SGG SGGG SGGG SGGG. This gains 3 bits in 18 ticks. |
| [Allowance witness](GraphLower.lean) | A path of 109 ticks gains 25 bits. Its cost is $6\cdot25-109=41$. |

The exact graph rate is therefore **1/6**. At this rate the smallest
allowance is **41/6 bits**. Neither witness asserts that one integer
follows the path. The earlier argument uses an 11-bit allowance after
accounting for incomplete gaps. Here the graph tracks individual moves,
including those incomplete gaps, directly.

### Why the graph check fits

The [historical code](../../../claude/review/checks/structure-1494/cegar_check.py)
stores 515 states for sequences of gaps. Our
[original Lean definition](../../../lean/OELGroupingExclusions.lean)
stores the longest prefix of the future that is a proper suffix of
a forbidden word. Prepending moves reads the word backward. The
[generator](graph.py) counts 1,670 distinct contexts and 3,340 cases,
one per context and move. Of these, 430 complete a forbidden word
and 2,910 transfer to another context.

Computing a longest match from scratch for each transition is expensive.
The [indexed checker](../../../lean/OELGroupingIndexedPrices.lean) proves
the original `Checked` statement using local witnesses.
A row offers a price for any context beginning with its
pattern. For each preceding move the row must supply either

- a forbidden word matching the beginning of the extended pattern, or
- a matching row whose price covers the original price plus the move's cost.

Each row names a proper suffix by a word index and a cut. The checker
follows an address in a balanced tree and verifies the actual match and
inequality. The empty pattern covers all contexts. Take the maximum
applicable price at each vertex. A witness for the maximizing row still
matches after extending the context, since the new recorded context is
at least as long as every matching proper suffix. This proves the price
inequality on the original graph. The counts and ordering of the proposed
rows are not logical premises.

## Three longest records

| Record | Moves | Inclusive starting width | Prefix entries | Largest layer |
|---|---:|---:|---:|---:|
| [80](covers/Long80.lean) | 134 | 143 | 7,731 | 176 |
| [65](covers/Long65.lean) | 117 | 126 | 6,169 | 184 |
| [88](covers/Long88.lean) | 112 | 121 | 3,097 | 75 |

The [existing prefix proof](../../../lean/OELGroupingGuardPrefixes.lean)
allows any of the three scanner states to enter the retained leading
bits at each tick. Keeping nine initial bits above the cut leaves at
least one low bit to discard per tick. A proof can forget additional
low bits when a shorter prefix already blocks the remaining moves.

The [generator](covers/build.py) records whether a prefix blocks all
choices, admits every choice, or needs more information. Either
universal answer persists when low bits are added. This lets the
generator stop exploring many branches. Only the blocking certificates
go to Lean. A [verified byte table](covers/FastScan.lean) speeds up
the same scanner, and a [tree lookup proof](covers/CoverTree.lean)
maps successful searches back to the original list check.

## Logical boundary

The GGGG ban is a separate, unconditional premise already proved in
[the guarded experiment](../groupings-guarded/Record52.lean). In addition
to records 1, 7, 21, 22, 24 and 52, this pilot checks 65, 80 and 88.
[The bridge](Conditional.lean) checks the word identities and counts the
remaining 82. If all 82 exclusions hold from width 143, then Lean proves
for all nonnegative starting integers and all times

$$
6\bigl(w_t-\max(w_0,143)\bigr)\le t+41.
$$

The condition occurs explicitly in `bound_if`. The historical SAT
results are not inserted as axioms. Until the remaining cases are
checked, the [unconditional 3/13 proof](../groupings-guarded/README.md)
continues to apply. Even the tighter ceiling allows positive growth.

## Replay

From the repository root, use Python 3.10+ and the pinned Lean toolchain.

~~~sh
bash orbit-evolution-lab/experiments/groupings-sixth/graph-replay.sh
bash orbit-evolution-lab/experiments/groupings-sixth/covers/replay.sh
~~~

Alternatively run the following once to replay both checks together with
the guarded proofs and the conditional application.

~~~sh
bash orbit-evolution-lab/experiments/groupings-sixth/replay.sh
~~~

The scripts regenerate the data, compare the files byte for byte, compile
with warnings treated as errors, print axiom dependencies and independently
replay the new modules with `leanchecker`. No SAT solver is required.
