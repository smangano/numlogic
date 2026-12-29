# One growth bound for machines 1494, 14031 and 18015

[All-input theorem](Complete.lean) · [The 91 words](SixthWords.lean) ·
[Graph certificate](GraphUpper.lean) · [Matching graph witnesses](GraphLower.lean) ·
[Exclusion proofs](covers/) · [Replay](#replay)

Fix any of the three machines. Let $w_t$ be the binary width after $t$
ticks, with zero assigned width zero. For **every natural number as
input and every time**, [`Sixth1494.sharedBound`](Complete.lean) proves

$$
6\bigl(w_t-\max(w_0,143)\bigr)\le t+41.
$$

For example, an input of 200 bits can have at most 225 bits after
109 ticks, since $(109+41)/6=25$. This ceiling still permits unbounded
growth. Whether every orbit eventually repeats remains open.

## Why the same proof works three times

All three machines scan from the low bit, then discard the low output.
After [renaming states](ScannerStarts.lean), 1494 starts each scan in A,
14031 in B and 18015 in C. The renaming also checks what the scanner
emits on the zeros above the input. Each machine keeps its own start
state throughout the orbit.

When a proof keeps only the leading bits, the unexamined lower bits
determine which state arrives at the cut. The [prefix check](../../../lean/OELGroupingGuardPrefixes.lean)
already tests **every** incoming state on each move. Changing the start
therefore requires no change to the stored prefix layers. For example,
the first layer for four consecutive gains (GGGG) keeps just the
binary prefixes `10` and `11`. A first gain yields `1110` or `1111`,
so the proof keeps just `111`. Two more gains force `11101` and then
`1110100`. No arrival state then permits a fourth gain. This cover
suffices from width 13, well below the common threshold of 143.

The differences at small widths matter. On 14031 the integers 0 and 1
form a two-cycle. The proof checks both small inputs in all three
scanner states. From width two onward each tick gains one bit or loses
two, so a row crossing 143 from below must hit 143 exactly.

There are two different proof obligations in
[the earlier SAT and paper argument, §6](../../../notes/1494-speed.md#6-forbidden-patterns-the-ceiling-from-above).

1. How fast can a string of width changes grow if it avoids the 91
   [released words](../groupings-audit/records.csv) and GGGG?
2. Which of those exclusions hold on the **actual scanner**, for every
   starting input above the stated threshold?

Lean now checks both parts. The historical search supplied the words.
The proof does not assume any SAT refutation, the correctness of the
search, or the completeness of the list as a catalogue of impossible moves.

## How the 91 exclusions fit together

| Records | Count | Proof |
|---|---:|---|
| 7, 21, 22, 24 | 4 | [Short covers](ShortCovers.lean) suffice from widths 16, 18, 15 and 17 respectively. |
| 52 | 1 | A short cover suffices from width 17. |
| 1 | 1 | [Leading prefixes](../groupings-guarded/RecordOne.lean) suffice from width 49. |
| 65, 80, 88 | 3 | The [pilot](covers/) checks widths 126, 143 and 121 respectively. |
| [Remaining records](covers/remaining.csv) | 82 | For each word of length $L$, [prefix covers](covers/build.py) suffice from width $9+L$. |

The five short records and the separate GGGG ban use 66 prefix entries.
For 1494 alone, [the original reader](../groupings-guarded/Record52.lean)
also proves the GGGG ban and four exclusions at every width and the
sharp threshold of 5 for record 52. The [pilot](Conditional.lean) retains
these stronger statements for that machine.

In [Complete.lean](Complete.lean) Lean removes the six short words from
the graph list and compares the remaining 86 with the words of the
existing covers, in order. It checks $9+L \le 143$ for every word of
length $L$. The longest has 134 moves. No sharp threshold for the
other two machines is required.

To allow small inputs, [the last crossing argument](../../../lean/OELGroupingGuarded.lean)
uses only the final stretch that stays at or above 143 bits. A move can
gain at most one bit, so a crossing from below enters at exactly 143.
If the orbit finishes below the threshold the bound already holds.
On 1494 the earlier [3/13 bound](../groupings-guarded/README.md) still has a
smaller starting threshold and can be tighter at short times.

## Timing and scope

The original 1494 pilot had two checks with 30-minute budgets, run in parallel on the
Mac Studio. From the start of the pilot at 02:44:36 UTC on 29 December
2026 the graph and matching witnesses took under seven minutes to develop
and check. The three exclusions finished kernel replay after 10 minutes
32 seconds. With the core Lake modules already built, separate replays
took about 17 seconds for the graph and 135 seconds for the exclusions.

After [independent review](https://github.com/smangano/numlogic/commit/da682947f67852d0f429c3944a878c4a392fb1e3),
the follow-up had two hours total and ten minutes per new record,
including any fallback. Eight workers generated, compiled and replayed
all 82 records in 66.25 seconds. Record 89 took the longest at 20.44
seconds. The 4,154 moves required 63,862 prefix entries. Record 73 had
the largest cover (2,552 entries) and record 55 the largest single layer
(77 entries). All 82 used compressed covers. The fallback was exercised
on a synthetic control only. The complete theorem passed kernel replay
at 03:14:35 UTC, under four minutes after the follow-up began, with
the old proofs replayed in parallel.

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

## Replay

From the repository root, use Python 3.10+ and the pinned Lean toolchain.

~~~sh
bash orbit-evolution-lab/experiments/groupings-sixth/replay.sh
~~~

The script uses two workers by default. Set `OEL_JOBS=8` to reproduce
the local parallelism. Add `--keep` to retain the temporary directory
with all 82 generated Lean modules and per-record logs. For just the
earlier feasibility checks use `--pilot`.

The scripts regenerate the graph and long covers, compare the sources to
checked-in files or their [recorded hashes](covers/remaining.csv), compile
with warnings treated as errors and replay each proof with `leanchecker`.
Lean checks the six short covers directly from [their lists](ShortCovers.lean).
The hashes check reproducibility only. The replay checks that the shared
theorem reports just `propext` and `Quot.sound`. No SAT solver is required.
