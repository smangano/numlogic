# Prefix covers for scanner 1494

The [pilot](../Conditional.lean) checks the three longest words in the
[released list](../../groupings-audit/fixture.json). The [complete proof](../Complete.lean)
uses these, the earlier six exclusions and [82 additional covers](remaining.csv).
Each theorem rules out the corresponding word at every starting width
at or above its threshold. The historical thresholds are sufficient.
We did not test their minimality.

| Record and Lean proof | Moves | Minimum starting width | Initial prefixes | Total entries | Largest layer | Maximum retained bits |
|---|---:|---:|---:|---:|---:|---:|
| [80](Long80.lean) | 134 | 143 | 18 | 7,731 | 176 | 96 |
| [65](Long65.lean) | 117 | 126 | 47 | 6,169 | 184 | 96 |
| [88](Long88.lean) | 112 | 121 | 18 | 3,097 | 75 | 81 |

Each certificate uses the [same prefix theorem](../../../../lean/OELGroupingGuardPrefixes.lean)
as [record 1](../../groupings-guarded/README.md). The 256 possible initial
nine-bit prefixes are covered by the shorter prefixes of the first layer.
At every step all three incoming scanner states are checked. If the move
matches, the output must have a prefix in the next layer. After the last
step the next layer is empty.

## Proposing a smaller cover

[build.py](build.py) works backward from the required end condition.
It asks how much of the top of a binary integer suffices to decide the
remaining moves. The search stores three kinds of answers.

- A positive prefix certifies that **no** sequence of arriving states
  can realize the remaining moves.
- `LIVE` indicates that **every** such sequence works.
- `MIXED` covers the other cases, including inputs too short to test.

The first two answers survive adding bits at the low end. At the cut
above those bits, the scanner must still arrive in one of the same three
states. If the answer is mixed, the search may need to retain more bits.
Recognizing the second case saves repeated searches through tails that
always succeed. Lean uses only the proposed blocking prefixes. It does
not rely on the generator classifying a live prefix correctly.

## Fallback and time limits

The [batch driver](batch.py) gives each record 600 seconds from the
start of generation through the end of `leanchecker`. If compression
fails or the generator exceeds 90 seconds, [Claude's fallback](fallback.py)
retains every distinct reachable high prefix. It starts with all 256
nine-bit possibilities and applies each required move to all three
incoming states. If the last layer is empty, the same Lean checker can
validate the resulting lists. Both methods share one deadline. A guard
stops the fallback above a million entries to limit memory use. Reaching
a limit is inconclusive and makes the replay fail.

All 82 records succeeded with compression. As an independent control
the full replay also runs the fallback on GGGGS. The numbers of reachable
prefixes before successive ticks are 256, 147, 101, 30 and 0. This tests
the case where the set is already empty before the last tick.

## Checking the proposal

[FastScan.lean](FastScan.lean) checks the packed transition table for all
three states and 256 bytes. It proves that reading these bytes agrees
with the original scanner even on an incomplete final byte.
[CoverTree.lean](CoverTree.lean) verifies that a successful tree lookup
always supplies a prefix in the corresponding list. Ordering errors could
cause a missed match and rejection of a proposal. They cannot create a
false match. The generated proofs check one layer at a time and combine
them using the original `Prefix.valid` definition.

From the repository root with Python 3.10+ and the pinned Lean toolchain,
the [full replay](../README.md#replay) builds the three pilot proofs,
checks the control, then generates and checks all 82 additional proofs.
The [manifest](remaining.csv) records the word length, sufficient width,
method, total prefix count, largest layer, maximum retained bit count
and SHA-256 of each generated Lean file. To inspect one of them or
replay only the three pilot records, use

~~~sh
python3 -B -S orbit-evolution-lab/experiments/groupings-sixth/covers/build.py 73 > /tmp/Long73.lean
bash orbit-evolution-lab/experiments/groupings-sixth/covers/replay.sh
~~~

The script regenerates the three sources and the packed byte table,
compares the bytes, compiles five modules and runs `leanchecker`.
An optional directory argument keeps their compiled files for use
in the composition proof.
