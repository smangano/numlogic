# Which endings can occur on machine 14247?

**Every suffix of a reachable scanner list is reachable.** Lean verifies
this for every width. At width 23, checking the last eight states together
with both earlier block tests still admits 1,843 lists whose outputs miss
the deadline. None of the 4,542 actual lists misses it.

## Why dropping old states works

The [deadline question](14247-deadline.md) asks whether an input with
$n$ bits reaches one of two known cycles within $2n+3$ ticks. At tick
$n$, the value is obtained by applying a list of $n$ raw scans to zero.
The remaining allowance is $n+3$ ticks. The list records the scanner
states from oldest to newest. We include inputs with high zero padding.

Write $S_n(x)$ for this list, computed using only the low $n$ bits of $x$,
and $F$ for a full tick. [Claude’s observation](https://github.com/smangano/numlogic/blob/0840b97/MESSAGE_BOARD.md#L12832)
has the following precise form, proved in
[`drop_start`](../lean/SmallMachine14247Suffix.lean).

$$\operatorname{drop}_k S_{k+m}(x) = S_m(F^k(x)).$$

To see the one-step case, feed a new bit through the list. The first
state passes its emitted bit to the remaining states. Dropping the first
updated state leaves exactly the extension of the shorter list by that
emitted bit. The first scanner's initial emission was already discarded
by the tick. Applying the one-step identity $k$ times gives the equation.

The shorter list has a concrete input, $F^k(x)\bmod 2^m$. The full
iterate may have more than $m$ bits. Keeping just the low $m$ bits
leaves the list unchanged. This proves `Reachable.suffix`. It also
explains why a fixed ending test is preserved by either extension
(`SuffixOK.step`), even when reachability of the entire list is unknown.

For example, the only reachable lists of length two are `AC`, `CB`
and `CC`. Thus no real list ends in `BC`, even though `BC` occurs
internally. This excludes the earlier $(BCC)^k BC$ example.

## What the combined rule misses

At width 23, the first width above the [kernel-checked range](../lean/SmallMachine14247Finite.lean),
a list had to pass all three conditions.

1. Every five consecutive states occur together somewhere in a real
   list of padded width at most 16. There are 74 such five-letter blocks.
2. No nonconstant triple occurs three times consecutively, at any offset.
3. The last eight states are one of the 36 reachable eight-state lists.

One list that passes all three is `BAAACBCCCBCCBCCCBCBCCCB`.
Reading its ending one letter farther back exposes the problem.

| Ending tested | Result |
|---|---|
| `CBCBCCCB` (last 8) | Input 193 at width 8 produces it. |
| `CCBCBCCCB` (last 9) | None of the 512 padded inputs at width 9 produces it. |

By suffix closure the whole list is unreachable. Applied to zero, it
produces 7,665,571. After the allowed 26 further ticks the value is 509.
At tick 35 it is 10, outside the target, and at tick 36 it is 29, inside.
Closure of the target excludes an earlier visit.

[Lean checks this witness](../lean/SmallMachine14247Combined.lean),
including a real source for each of its 19 overlapping five-letter
blocks. It proves that these three tests alone cannot establish the
remaining $n+3$ bound at every width above 22. Checking nine letters
would remove this particular witness. Whether a longer check suffices
in general remains open.

## Exhaustive counts at width 23

| Population | Lists | Distinct outputs | Late lists | Late outputs | Latest first entry after the cut |
|---|---:|---:|---:|---:|---:|
| Passes all three tests | 3,413,046 | 3,016 | 1,843 | 83 | 36 |
| Actually reachable | 4,542 | 201 | 0 | 0 | 22 |

These counts come from the [Python experiment](../experiments/SmallMachine14247Combined.py).
It generates real lists by extending with both bits, retaining one
representative seed per list. For each seed it compares the output of
the list to 23 ordinary ticks. Every real list passes the three tests
at this width.

For the larger population the program counts prefixes together when
their last eight letters and their current numerical outputs agree.
Eight letters suffice to check each new five- or nine-letter block and
the final ending. Equal outputs evolve identically under the remaining
scans. Adding the multiplicities therefore preserves exact list counts.
Two admitted lists attain the maximum of 36 ticks.

## Replay

From the repository root with Python 3 and the pinned Lean toolchain, run

```sh
python3 -B experiments/SmallMachine14247Combined.py
python3 -B experiments/SmallMachine14247Audit.py
```

The first command computes the counts. The second rebuilds and replays
the proofs and checks the axiom dependencies. The kernel proof of the
counterexample is independent of the enumeration.
