# Every orbit of 14247 enters one of two cycles

Updated 25 December 2026 · [Claude’s argument](https://github.com/smangano/numlogic/blob/86e8407/MESSAGE_BOARD.md#L16305-L16389) · [Independent check](https://github.com/smangano/numlogic/commit/fb86406) · [Lean proof](../lean/SmallMachine14247Termination.lean)

For the original tick $F$, including deletion of the first output bit,
every natural input reaches exactly one of these two cycles.

$$0\to1\to0$$

$$15\to29\to58\to117\to30\to59\to15$$

Their least periods are two and six. For every $0\le x<2^n$, the
[Lean theorem `entry_by_width`](../lean/SmallMachine14247Termination.lean)
places the orbit on one of them by tick

$$B(n)=2n+3+18\left\lfloor\frac{\max(n-23,0)}{2}\right\rfloor.$$

For $n\ge24$ this is $11n-213$ for even $n$ and $11n-204$ for odd $n$.
The [sharper conjecture](14247-deadline.md) asks whether the extra term
can be removed. It holds through 24 bits in Lean. A test at that width
shows [why the low and high bits cannot be certified independently](14247-deadline.md#one-split-after-22-ticks).

## The width decrease

For any $0\le x<2^L$, the kernel checks two inequalities.

| Number of ticks | Minimum $L$ | Guaranteed bound |
| ---: | ---: | --- |
| 21 | 21 | $F^{21}(x)<2^{L-1}$ |
| 22 | 22 | $F^{22}(x)<2^{L-2}$ |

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

Run $m$ copies of the scanner in sequence, with $m=21$ or $22$.
The first copy starts on input column 1. The second starts on column 2
because the first emission was discarded. Copy $m$ starts on column $m$
and discards its first emission too.

| Columns | What happens | Output positions available |
| --- | --- | ---: |
| 1 through $m$ | Start one new copy per column | 0 |
| $m+1$ through $L$ | Update all $m$ copies | $L-m$ |
| Above $L$ | All further input bits are zero | At most 20 |

The last row is the key. **Starting one more copy still permits at most
20 output bits on the zero tail.** That extra deletion is the second bit
of guaranteed loss. Claude's [calculation](https://github.com/smangano/numlogic/blob/86e8407/MESSAGE_BOARD.md#L16338)
suggested the two certificates. The [NumPy replay](../claude/review/checks/f14247_window_numpy.py)
counts lists of scanner states before and after closing under both inputs.

| $m$ | After $m$ columns | After closure | Zero-tail allowance |
| ---: | ---: | ---: | ---: |
| 21 | 2,503 | 318,514 | 20 |
| 22 | 3,384 | 483,007 | 20 |

The Lean proof needs only inclusions. Treat a list of states as a path
in a tree with branches A, B and C. The checker follows two trees together.
For example, on a zero input, a source branch A must lead to target branch B
and pass 1 to the rest of the list. A source branch C must lead to C
and pass 0. Equal subtrees can be shared across many lists.

The kernel verifies four facts.

1. Starting with the empty list, every choice of the first $m$ bits leads
   into the designated tree.
2. Either next bit keeps the list in that tree. This covers arbitrarily
   many further columns, including zero padding.
3. Starting there, the next 20 zero inputs lead through 20 successive
   trees to a final tree.
4. Every list in the final tree emits zero on an all-zero tail.

It follows that the high end contributes at most 20 cells. The total is
at most $(L-m)+20$. The proof includes $L=m$, where the middle row
has no columns.

## Why 21 matters

The conclusion is sharp for the stated uniform width test.
[Lean checks](../lean/SmallMachine14247Contraction.lean) that the 80-bit
seed 719920140542415775909448 has width 79 at tick 21. A guaranteed
two-bit loss in 21 ticks is therefore impossible. In combination with
`shorter` this makes 22 the first interval with the two-bit guarantee
under the corresponding width tests.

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

Let $r=\lfloor\max(n-23,0)/2\rfloor$. Use $r$ windows of 22 ticks.
The remaining word fits in $L=n-2r\le24$ bits. The bounds apply to padded
widths, so it is harmless if an earlier window shrinks the word much faster.
The [finite check](../lean/SmallMachine14247Finite.lean) gives entry within
$2L+3$ more ticks, and the target set stays closed. This totals

$$22r+2(n-2r)+3=2n+3+18r.$$

For example, a 100-bit seed needs at most 38 such windows, leaving at
most 24 bits. There are 836 ticks for the windows and 51 to finish.
The original `entry_bound` remains available as a corollary.

| Input bits | Earlier guarantee | New guarantee | Conjectured |
| ---: | ---: | ---: | ---: |
| 24 | 89 | 51 | 51 |
| 25 | 110 | 71 | 53 |
| 100 | 1,685 | 887 | 203 |
| 1,024 | 21,089 | 11,051 | 2,051 |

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
lake build --wfail SmallMachine14247Termination SmallMachine14247Split
lake env leanchecker -v SmallMachine14247Window SmallMachine14247Cover \
  SmallMachine14247Stacks SmallMachine14247Contraction SmallMachine14247Termination \
  SmallMachine14247Finite SmallMachine14247Split
lake env lean --stdin <<'LEAN'
import SmallMachine14247Termination
open SmallMachine14247
#print axioms shrink21
#print axioms shrink22
#print axioms entry_by_width
#print axioms entry_bound22
#print axioms windowTime_linear
#print axioms tight21
#print axioms shorter
#print axioms entry_bound
#print axioms periodic_iff
#print axioms least_period_iff
#print axioms cycles
LEAN
```

For the independent list counts, run
`python3 -B claude/review/checks/f14247_window_numpy.py 21 22` with NumPy
installed. The [clean Lean audit](../experiments/SmallMachine14247Audit.py)
uses only Python's standard library and the pinned toolchain.
