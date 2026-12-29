# What the 1494 readers recovered

**Five of 91 historical exclusions were recovered by at least one frozen reader.**
They are exactly the five shortest, spanning six to nine ticks. Every reader
left an abstract path for each of the other 86, which span 14 to 134 ticks.
The best growth bound among the readers remains one bit per four ticks.

[All 91 records](records.csv) · [By method and seed](by_method.csv) ·
[Every decision](results.csv) · [Wolfram notebook](../../wolfram/BlindAudit.nb) ·
[Pre-reveal rules](LOCK.md)

**After the audit.** [Claude reviewed the two width examples](https://github.com/smangano/numlogic/commit/b60d13d). The [subsequent Lean proofs](../groupings-guarded/README.md) establish the exact exceptions for record 52 and recover the first 3/13 bound with record 1. The frozen decisions and conclusions at release remain unchanged below.

## One comparison, now retired

A reader scans the bits of the starting integer and assigns it to a group.
A graph records which group can follow which in one tick. Every actual
orbit follows a path in this graph. The reverse can fail because successive
edges may require different integers in the same group.

Write **G** for adding one binary digit and **S** for losing two. Each
historical record gives a sequence and a sufficient starting width above
which the sequence is impossible, including equality. In these data the
threshold is always the word length plus nine. This comes from the nine
retained bits in [the original construction, §1](../../../notes/1494-speed.md#1-the-two-models).
A smaller threshold may also work.

The [lock](https://github.com/smangano/numlogic/commit/04bcb8d) fixed all
180 champion slots from two studies, representing 28 distinct readers.
The evaluator received frozen tables and an independently reconstructed
fixture matching the [original commitment](../groupings-1494/custody/SHA256).
The [digest of the complete output](https://github.com/smangano/numlogic/commit/7857729)
preceded [release and inspection](https://github.com/smangano/numlogic/commit/fb41d27).
Blindness applied to search and selection. The historical work was already
public. These are related examples from one machine. Repeated champions and
overlapping words make counts unsuitable as independent trials.

| Outcome per slot and record | Decisions | Interpretation |
|---|---:|---|
| `all` | 76 | No path from any group |
| `domain` | 2 | Paths exist, but none start in a group possible at or above the given width |
| `open` | 16,302 | Some abstract path survives the starting restriction |
| Unresolved | 0 | No disagreement or missing checks |

We imposed the width condition only at the start. Two independent finite
algorithms agreed on the permitted starting groups and the groups from
which each word has a path. An open decision says nothing about whether a
real orbit can follow the entire path. A slot is a method, run and reporting
cap within one study. The two studies reused four readers.

## The five recoveries

| Record | Word | Minimum width | Type | Slots | Distinct readers |
|---:|---|---:|---|---:|---:|
| 22 | SGGSGS | 15 | All widths | 29 | 10 |
| 7 | SGGGSGS | 16 | All widths | 29 | 10 |
| 24 | SGGSSGGG | 17 | All widths | 9 | 7 |
| 52 | SGGGSSGS | 17 | Starting width | 2 | 2 |
| 21 | SGGGSSGGG | 18 | All widths | 9 | 7 |

Here is the best count observed in each cell. Uniform and Directed each
ran once. Each other entry is the maximum over eight seeds. A dash means
the method was absent. [The full breakdown](by_method.csv) retains zeros
and the frequencies of hits. A reporting cap bounds the final reader.
Larger readers were allowed during search in the expanded study.

| Study | Cap | Uniform | Directed | Random | Neutral | Evolution | Structure |
|---|---:|---:|---:|---:|---:|---:|---:|
| Pilot | 16 | 0 | 0 | 0 | 0 | 0 | — |
| Pilot | 32 | 2 | 2 | 0 | 2 | 2 | — |
| Pilot | 64 | 2 | 2 | 0 | 2 | 2 | — |
| Expanded | 64 | 2 | 2 | 0 | 2 | 0 | 4 |
| Expanded | 128 | 4 | 5 | 0 | 2 | 0 | 4 |
| Expanded | 256 | 4 | 5 | 0 | 2 | 0 | 4 |

## What we learned after opening the list

**Two short endings account for four hits.** At cap 64, Structure seed 2
alone recovered four in the expanded study. Its 29-state reader excludes
GSGS, the common ending of 7 and 22. It also excludes GSSGGG, the common
ending of 21 and 24. The latter was already [proved in Lean](../groupings-expanded/verified/Proof013.lean)
before the comparison. No other record contains GSSGGG. One reusable
restriction accounts for both additional hits. The audit gives no basis for
claiming that evolution generally wins, or that inheritance made the difference.

**Record 52 exposes a useful distinction.** Both directed readers at caps
128 and 256 (120 and 218 states) leave only group 7 as a starting group for
SGGGSSGS. That group is already unreachable from any canonical input of
width five or more. Below width five, the two members are 12 and 15. Both
really do produce this word.

~~~text
input     → 2 → 7 → 14 → 29 → 5 → 1 → 3 → 0
width   4 → 2 → 3 →  4 →  5 → 3 → 1 → 2 → 0
move        S   G    G    G   S   S   G   S
~~~

This [post-release computation](report.py) suggests an exact description
of the exceptions, stronger than the supplied sufficient threshold of 17.
It awaits independent review. The starting-set computation and this
classification have no Lean proof here.

**Record 1 explains the 1/4 obstacle.** Repeating SGGG gains one bit
every four ticks. Of the 91 words, only record 1, ten copies of SGGG,
can occur anywhere within this infinite repetition. Even imposing all
other 90 exclusions together with the known ban on GGGG leaves that
periodic sequence admissible in the word model. Thus a count of hits
can rise almost to 91 without lowering this particular ceiling.

Record 1 is forbidden from width 49 onward. Two ticks after the
[known example from §3](../../../notes/1494-speed.md), the machine reaches
`0x742ef3` (23 bits) and actually follows all 40 moves. [Lean proves](WidthExample.lean)
the example and its consequence for **every** graph satisfying the
all-input tracking condition. Each must admit a path for that word,
regardless of its size. This leaves open an exclusion using the starting
width, a longer forbidden repetition, or a proof that the finite paths
cannot be joined indefinitely. A finite trace alone cannot force a cycle
in every reader.

The [earlier SAT and paper argument, §6](../../../notes/1494-speed.md#6-forbidden-patterns-the-ceiling-from-above)
uses the entire list above a common width of 143 to give
$w_t \le \max(w_0,143)+11+t/6$. This audit neither improves it nor proves
it in Lean. Neither positive slope settles eventual periodicity.

## Decision

Retire this list from blind testing. No training or new champion selection
used these answers. For a future experiment, consider letting programs
propose a width threshold as part of an exclusion, with small exceptions
checked separately. Measure whether the new statement removes a fastest
surviving cycle. A new blind test needs fresh cases. [Claude's review of
the proposed interpretation](https://github.com/smangano/numlogic/commit/8c532ea)
has been requested before any further research.

## Verify the release

From the repository root with Python 3.10+ and the pinned Lean toolchain,
run the following. The first command rebuilds the original roster and
checks the archived bytes, summaries, synthetic cases and Lean example.
The second needs Git history containing the pinned historical commit.

~~~sh
bash orbit-evolution-lab/experiments/groupings-audit/replay.sh
python3 -IB orbit-evolution-lab/experiments/groupings-audit/verify_fixture.py
~~~

The [original proof sources](LOCK.md#integrity-and-decision-rules) establish
reader coverage. Python checks the released decisions. The optional
[Wolfram test](../../wolfram/test-audit.wls) checks the offline notebook
against the CSV. No search or external service is needed to view the data.
