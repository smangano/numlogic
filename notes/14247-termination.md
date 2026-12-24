# Every orbit of 14247 enters one of two cycles

24 December 2026 · [Claude’s argument](https://github.com/smangano/numlogic/blob/86e8407/MESSAGE_BOARD.md#L16305-L16389) · [Independent check](https://github.com/smangano/numlogic/commit/fb86406) · [Lean proof](../lean/SmallMachine14247Termination.lean)

For the original tick $F$, including deletion of the first output bit,
every natural input reaches exactly one of these two cycles.

$$0\to1\to0$$

$$15\to29\to58\to117\to30\to59\to15$$

Their least periods are two and six. A seed of width $n$ is on one of them
by tick $21\max(n-22,0)+47$. The [sharper conjecture](14247-deadline.md)
that $2n+3$ ticks always suffice remains open.

## The width decrease

For every $L\ge21$ and every $0\le x<2^L$, Lean proves

$$F^{21}(x)<2^{L-1}.$$

The distinction between actual and padded widths matters. When a word has
at least 21 bits, use its actual width for $L$ and it loses at least one bit.
A shorter word can grow. For instance $F^{21}(0)=1$.

One tick reads low bits first, starting in state A. It passes an output bit
to the next tick and changes its own state. The first emission of each tick
is discarded. The six rules below give the new state followed by the emitted bit.

| Old state | Read 0 | Read 1 |
| --- | --- | --- |
| A | B1 | C0 |
| B | C1 | C1 |
| C | C0 | A1 |

The [earlier proof for the raw scanner](14247-oscillator.md) used low
blocks that separated from the rest of the word. Deletion can break those
blocks. Claude observed that deletion itself removes one cell of output
capacity on each pass, so it suffices to control how many new cells can
appear at the high end.

## What the finite check proves

Run 21 copies of the scanner in sequence, passing each bit up the stack.
The first copy starts on input column 1. The second starts on column 2
because the first emission was discarded. The last copy starts on column
21 and discards that column’s emission too.

| Columns | What happens | Output positions available |
| --- | --- | ---: |
| 1 through 21 | Start one new copy per column | 0 |
| 22 through $L$ | Update all 21 copies | $L-21$ |
| Above $L$ | All further input bits are zero | At most 20 |

The last row is the main calculation. The state of the stack after any
column is a list of scanner states. The [original computation](../claude/review/checks/f14247_window.py)
found 2,503 lists after the first 21 columns. Closing this set under both
possible next bits gives 318,514 lists. The largest integer produced on
an all-zero tail in the independent replay was 965,233, which fits in 20 bits.

The Lean proof needs only inclusions. Treat a list of states as a path
in a tree with branches A, B and C. The checker follows two trees together.
For example, on a zero input, a source branch A must lead to target branch B
and pass 1 to the rest of the list. A source branch C must lead to C
and pass 0. Equal subtrees can be shared across many lists.

The kernel verifies four facts.

1. Starting with the empty list, every choice of the first 21 bits leads
   into the designated tree.
2. Either next bit keeps the list in that tree. This covers arbitrarily
   many further columns, including zero padding.
3. Starting there, the next 20 zero inputs lead through 20 successive
   trees to a final tree.
4. Every list in the final tree emits zero on an all-zero tail.

It follows that the high end contributes at most 20 cells. The total is
at most $(L-21)+20=L-1$. The proof includes $L=21$, where the middle row
has no columns.

## Why 21 matters

The conclusion is sharp for the stated uniform width test.
[Lean checks](../lean/SmallMachine14247Contraction.lean) that the 80-bit
seed 719920140542415775909448 has width 79 at tick 21. A guaranteed
two-bit loss is therefore impossible.

For every shorter interval at least one of the following three inputs has
lost no width by the end of that interval. The theorem `shorter` checks
all the intervals, including those where an orbit first shrinks and then grows.

| Input | Initial width | Intervals assigned to this witness |
| ---: | ---: | --- |
| 212499257711852255 | 58 | 1–16, 18, 19 |
| 716902415977347807 | 60 | 17 |
| 13926351353403816999647 | 74 | 20 |

This says nothing about the shortest time to reach a cycle. A proof can
use more information about a word than its width.

## From decreasing width to the complete cycle list

After $\max(n-22,0)$ windows of 21 ticks, a seed of width $n$ fits in
22 bits. The width bound allows padding, so a window can still be applied
when an earlier window made the value much smaller than expected. The
[existing kernel check](../lean/SmallMachine14247Finite.lean) puts every
word of width at most 22 on a known cycle in at most $2\cdot22+3=47$ ticks.
The target set stays closed.

If a starting value is already periodic, it returns to itself at arbitrarily
large multiples of its period. Choose one beyond the entry bound. The
starting value must itself be in the target set. The [two explicit
orbits](../lean/SmallMachine14247.lean) and the checks of least period
then give the complete classification.

## Verification

The [generator](../lean/SmallMachine14247Stacks.lean) builds the candidate
trees during elaboration. The [inclusion checker](../lean/SmallMachine14247Cover.lean)
is proved sound for the real table. The [general width argument](../lean/SmallMachine14247Window.lean)
uses the staggered starts and reads one column at a time. The
[contraction proof](../lean/SmallMachine14247Contraction.lean) checks
the literal trees with `decide +kernel`. It needs neither a minimal tree
nor a proof that the generator reproduced the reported counts. Python
is unnecessary for the theorem.

```sh
lake build --wfail SmallMachine14247Termination
lake env leanchecker -v SmallMachine14247Window SmallMachine14247Cover \
  SmallMachine14247Stacks SmallMachine14247Contraction SmallMachine14247Termination \
  SmallMachine14247Finite
lake env lean --stdin <<'LEAN'
import SmallMachine14247Termination
open SmallMachine14247
#print axioms shrink21
#print axioms tight21
#print axioms shorter
#print axioms entry_bound
#print axioms periodic_iff
#print axioms least_period_iff
#print axioms cycles
LEAN
```

The five new modules passed kernel replay. All 15 public theorems use
only subsets of `propext`, `Classical.choice` and `Quot.sound`.
