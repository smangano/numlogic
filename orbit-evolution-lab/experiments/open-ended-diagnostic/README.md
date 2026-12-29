# D1 · What survived the predictions?

**The first apparent surprise was an ordinary width bound with an extra
variable.** Finishing the frozen queue gave 2,028 universal statements with
a replayed counterexample on a different table. The agreed elementary
rules left 780 unexplained. Adding more standard order rules left 355.
After reading those 355, we found short explanations for all of them
using the transitions. That last step was a human-directed analysis with
AI assistance. OEL did not invent those explanations.

[Scoring rules](CLOSE.md) · [Counts by cost and scope](coverage.tsv) ·
[Remaining comparisons by binding](comparisons.tsv) · [Original protocol](../../OPEN-ENDED-DIAGNOSTIC.md)

## What stopped the run?

Write $w$ for binary length with $w(0)=0$. On table 5 the triggering statement was

$$
w(x)=w(y) \quad\Longrightarrow\quad w(F(x))\leq w(y).
$$

Take $y=x$ to get $w(F(x))\leq w(x)$. Conversely, replace $w(x)$ by the
equal $w(y)$ in the unary law. The unary law was explicitly predicted and
verified on **this same table**. There is also a direct proof. The second
flush output is zero from every state, so after the first output is
discarded there are at most as many significant positions as input digits.

The [stop](checkpoint.json) after the second dispatch was correct under
the original rule. [Claude confirmed](https://github.com/smangano/numlogic/commit/3c952a4)
that the precise template was absent from his file, just as it was from
Codex's. Only equality reversal counted as rephrasing. The result shows
why counting exact misses inflated our apparent surprise.

All indices below are zero-based in [tables.json](tables.json). The
[review packet](REVIEW.md) assigns different short names for presentation.

## How much do the predictions explain?

The two forecasters made 9 and 17 predictions, expressed as 120 and 100
normalized templates. There were 191 distinct templates in their union.
All three [committed files](seals.json), including the separate ten-entry
reference list, matched their original SHA-256 digests. Claude published
[his original file](release/claude.json) and
[accepted the scoring plan](https://github.com/smangano/numlogic/commit/16de821).
The plan was fixed before opening the lists for this analysis, after the
forecasters knew their own expectations and the public questions.

A **binding** selects the actual table or pair of tables for a formula.
For example, a monotonicity formula true on five tables counts as five
instances and one template. A **contrast** is a replayed violation under
a substitution outside the original binding. A failed search for such a
violation proves nothing about other tables.

| Scope | All verified | With contrast | Exact match | After primary rules | After extended rules | Still unexplained |
|---|---:|---:|---:|---:|---:|---:|
| S · one input | 568 | 229 | 213 | 217 | 217 | 12 |
| P · two inputs | 1,056 | 487 | 12 | 385 | 405 | 82 |
| T · two tables | 1,338 | 1,312 | 643 | 646 | 1,051 | 261 |
| **Total** | **2,962** | **2,028** | **868** | **1,248** | **1,673** | **355** |

The match and deduction columns are cumulative on the 2,028 contrasted
instances. Codex matched 848 and Claude 167, with 147 in common.
The [closure calculation](deductions.py) starts with all 901 verified
instances of predicted templates. This includes 33 that had no observed
contrast. It never borrows a fact from a different table.

- **Primary, 380 additional instances.** Restrict guards, weaken equality
  or strict order, substitute a common image where justified, and
  introduce or identify variables. Two input lengths can be exchanged
  under the equal-width premise. Having equal higher bits does not by
  itself make the two outputs equal.
- **Extended, 425 more.** Allow transitivity, antisymmetry, reflexivity,
  equality under the same map, and monotonicity of width. In particular,
  strict numeric order gives only weak width order. A single-table fact
  can serve as a premise for a comparison involving that table. We assume
  no monotonicity of the scanner itself.

Of 293 contrasted templates, 92 matched exactly and 173 followed from
the primary rules on every contrasted binding. Extended rules covered
194 completely and 25 partially. They covered no bindings on 74 others.
Thus the last 355 instances span **99** templates. Two implementations
independently reproduced those totals. A different deduction system could
give different counts.

## Reading the remaining 355 directly from the tables

These are **retrospective explanations**. We inspected the remaining
comparisons before choosing the arguments. No performance estimate on new
machines follows. Here $F_i^k$ denotes $k$ complete ticks of table $i$.

| Additional argument | S | P | T | Total |
|---|---:|---:|---:|---:|
| Bounds from the input bits and the flush | 12 | 72 | 219 | 303 |
| Highest pair of input bits | 0 | 10 | 22 | 32 |
| Common higher output bits | 0 | 0 | 12 | 12 |
| Strict comparison from two low bits | 0 | 0 | 8 | 8 |

### 1. Bounds that apply at any input width

On tables 0, 1, 2, 4, 6 and 8 a zero input bit always emits zero.
Consequently every 1 retained after $k$ ticks occurs at a position
occupied by a 1 in $x$ shifted right by $k$ places. Tables 5, 7 and 9
always emit one on one, giving the opposite inclusion. These bounds
pass to the next tick by shifting the inclusion one further place.

Every table except 3 has a zero second flush emission from every state,
so its width cannot increase. Table 3 always emits a 1 during the two
flush steps following the leading input 1. This preserves at least the
input width. For example, comparing any of the six zero-preserving maps
against table 3 accounts for **189** instances, including different tick
counts and guards.

For $n\geq3$, use these facts to bound the two widths above and below
by $n-d$ and $n-e$ respectively. When $d>e$, both the width and value
comparisons are strict. A tie proves weak width order. For numeric order
at equal shifts, require the same input or a shared tail with at least
one bit removed. The pair guards used here give equal input widths
above the small cases. Check all inputs below four directly, including
the pair $(0,1)$ when the guard permits it.

### 2. The final two input digits

On tables 0, 1 and 4, inspect the emissions for the last two input
digits $b,1$ in reading order. For either $b$ and any incoming state
there is a 1 among those emissions. With $n\geq3$ both positions survive
the discarded first emission. The result has width at least $n-2$.
Two ticks of a zero-preserving scanner leave width at most $n-2$.
The comparison also holds below three bits because the two-tick side
is then zero.

### 3. A difference confined to the lowest output digit

For $i=6,8$ compare table $i$ with table 2. After two input bits,
the reachable state pairs give equal emissions and remain in this
relation on either next digit. [The finite check](bounds.py) follows
all successors, including zero padding. The first emission was discarded,
so at most the lowest output bits can differ. Hence

$$
F_i^2(x)\leq \lfloor F_i(x)/2\rfloor
=\lfloor F_2(x)/2\rfloor\leq F_2(x).
$$

This also explains the corresponding weak width inequalities.

### 4. Strictness visible in two low digits

For the eight remaining comparisons the left table preserves zeros and
the right table, 7, preserves ones. At equal tick counts $k$ the first
inclusion argument gives bitwise domination. To show strictness it is
enough to exhibit one differing bit. The lowest two output bits depend
only on the lowest $k+2$ input bits because each tick drops the first
emission and reads low to high. Here $k\leq2$. For all eight odd residues
modulo 16, the left low pair is strictly smaller than the right one.
The eight comparisons require only 64 such local checks. Padding is
legitimate because the third zero emission vanishes from every state,
which also covers all subsequent zero emissions.

## The much larger unanswered set

| Stage | Count |
|---|---:|
| Raw typed proposals, all costs through 21 | 5,050,950 |
| Distinct after 831,705 equality reversals | 4,219,245 |
| Excluded before screening | 2,044,420 |
| Completed fitting without a violation | 211,096 |
| Completed challenge without a violation | 206,966 |
| No applicable checker | 204,004 |
| Applicable, proved and replayed | 2,962 |

**98.57% of the survivors had no applicable checker.** Scope was classified
before proof search and none remained unknown. The single checker accepts
only value against value or width against width through two ticks, without
literals or shifted widths. At costs 19–21 all 60,246 survivors were
outside its scope. The [breakdown by cost and scope](coverage.tsv)
records both denominators and outcomes. The unsupported statements
include routine truths, possible falsehoods and questions of unknown
value. The high rate by itself cannot identify which tool to add.

The fitting panels used 512 distinct input numbers and the wider panels
used 5,120 others. Both used ten scanners and observations at ticks 0–6.
There were 63,877 completed fitting screens with one to three failures
and 2,341 more in the challenge phase. A fourth failure stopped a screen.
These figures describe the fixed stress panels.

The separate [reference audit](references.py) found six known forms
with eligible instances. Four appeared and were covered, one appeared
without support, and one required access to internal states outside the
grammar. All 16 eligible instances of the four covered forms verified.
Ten eligible instances of the unsupported form lacked a method. Four
other reference forms concerned retired machines and were excluded from
the generation denominator.

Sal waived the human assessment. The outside AI's truth labels agreed
with all ten proved and ten screen-refuted packet items. The other twenty
were discarded or unsupported by D1. That AI also supplied failures
outside D1's coverage. Its counterexamples could be checked directly,
including a missing second input for question 35. No measure of human
interest is available.

## Timing, evidence and reproduction

The [original run](checkpoint.json) used 45.32 CPU seconds for fitting,
16.54 for challenge and 0.45 through the second dispatch. Its supervisor
used 62.33 seconds through logging. The [separate follow-up](complete.py)
preserved both original dispatches, recovered the pending queue in order
and checked only those 2,960 entries. The additional work took 11.23 CPU
seconds including replay. The conservative checking charge was 14.395 of
900 seconds including the query, log closure and a two-second lookup
allowance. Analysis, archival and later independent audits are outside
the timed experiment. No retry, reserve access or evolutionary arm.

The proof evidence is finite induction checked in Python. The
[protocol](../../OPEN-ENDED-DIAGNOSTIC.md), [vocabulary](FREEZE.md),
[controls](calibration.json), [manifest](manifest.json) and
[seals](seals.json) describe the original test. The opened local files,
review key and original logs remain local. Public checks cover the
mathematics of all 780 claims left by the primary rules. Reconstructing
the attribution to both forecasts also requires the local files.

From this directory run

```sh
python3 -B -m unittest discover -v
python3 -B comparisons.py
```

[comparisons.tsv](comparisons.tsv) gives one line per normalized template
left by the primary rules. Each method column lists the public table
indices for which it applies first. A pair a,b binds A and B. A dash
means an empty set in these columns. The tests produce and independently
check the universal certificates for every listed binding.

With the local release directory available, [archive.py](archive.py)
restores both original screens without evaluating any machine. Verify in
a new directory on the frozen interpreter with

```sh
python3 -B archive.py restore "$NEW_DIR"
python3 -B complete.py "$NEW_DIR" --verify
python3 -B references.py "$NEW_DIR" > "$NEW_DIR/reference-audit.json"
python3 -B deductions.py "$NEW_DIR/deductions.json"
python3 -B comparisons.py "$NEW_DIR/deductions.json" | cmp - comparisons.tsv
```
