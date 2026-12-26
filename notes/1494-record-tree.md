# Can machine 1494 set a width record arbitrarily late?

**Open.** The [previous lower bound](1494-cycle-search.md#the-212-tick-hypothesis-is-false) was 384. Lean now excludes every fixed peak horizon below **505**. More importantly, it reduces the question to whether an explicit tree of scanner states has a node at every depth. One empty level would prove eventual cycling for **every** input. The first attempt to show that every node extends fails at depth ten.

[Follow-up on choosing a branch](1494-productive.md). Every node at a depth divisible by three has a child. Some of these nodes have no grandchildren. Lean also reduces the selection problem to one local equation on arbitrary words.

## What a late record excludes

Let $A$ be the unshifted scan from state A, $F(x)=\lfloor A(x)/2\rfloor$, and $w(x)$ the binary width, with $w(0)=0$. Time zero is the input. The candidate price is

$$P_h(x)=\max_{0\le i\le h} w(F^i x).$$

A working price satisfies $P_h(Fx)\le P_h(x)$ for every $x$. A strict record at time $t>h$ breaks this at $F^{t-h-1}x$. The old window ends at $t-1$ and the new one includes $t$. Conversely any increase in $P_h$ gives a strict record at time $h+1$ on the input where the increase occurs.

The seed can depend on the requested delay. Ruling out every fixed $h$ would also rule out [uniformly bounded adaptive peak horizons](../lean/SmallMachine1494FixedClock.lean). It would leave open eventual cycling, unbounded adaptive horizons and prices that use other information.

## A small dead end

The example $x=887\cdot 2^{10}=908288$ has these widths.

| Tick | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Width | 20 | 18 | 19 | 20 | 18 | 19 | 20 | 18 | 19 | 20 | **21** |

The ten low zeros buy ten unshifted scans of 887. At each tick one zero disappears. The scanner states entering the empty space above the original digits of 887, in time order, are

```text
A C A C A C B A C B
```

The [tree below](#the-finite-test) asks whether a longer record can have exactly this state list as its parent. **No.** A parent is obtained by processing one more zero column and removing a leading A. To produce this parent a reachable eleven-state list would have to produce `AACACACBACB`. Reversing a single column, [the gap rule](1494-columns.md#2-the-gap-rule) leaves only `AABBBBBACBA` or `CBBBBBBACBA`. The first has no valid predecessor. The second has only `BAAAAAABBAC`, which has none. No list in this backward search is the all-A starting list. [Lean checks the exclusion](../lean/SmallMachine1494RecordTree.lean) for input words of **any** length.

This eliminates one proposed induction. The list is one of six at level ten. Each of the other five has at least one child. Here are the exact small counts from [enumeration to closure](../experiments/SmallMachine1494RecordTree.py). Lean verifies the particular dead end independently of the counts.

| Depth | Reachable lists | Nodes | Leaves at previous depth |
|---:|---:|---:|---:|
| 7 | 149 | 1 | 0 |
| 8 | 257 | 2 | 0 |
| 9 | 433 | 2 | 0 |
| 10 | 703 | 6 | 0 |
| 11 | 1,141 | 10 | 1 |

## Removing the shift exactly

Since state A copies a low zero and stays in A, for $r>0$ and $0\le i\le k$,

$$F^i(2^k r)=2^{k-i}A^i(r),\qquad w(F^i(2^k r))=k+w(A^i r)-i.$$

Call $k$ a **compensated record** of $r$ if $w(A^k r)-k$ strictly exceeds $w(A^i r)-i$ for all $i<k$. Escape of the [raw scan](../lean/SmallMachineCopyRaw.lean) by itself leaves the subtraction of $i$ unpaid.

**[Replay theorem](../lean/SmallMachine1494Replay.lean).** Given $k$ and $w(x)>3^k+2k$, there is an $r>0$ such that for every $0\le i\le k$,

$$w(F^i x)-w(x)=w(A^i r)-i-w(r).$$

The proof must account for the moving low end. Keep a cut $k+3^k$ positions above the original bottom. At tick $i$ it is $k+3^k-i$ positions above the new bottom. The top is still nonempty because a tick loses at most two bits. The $k$ states entering this cut and the original bits above it determine the entire top history. Advancing the cut by one column feeds one bit through the state list. There are $3^k$ possible lists. Across the last $3^k$ columns below the cut a list repeats.

The key [loop lemma](../lean/SmallMachine1494Loop.lean) says that **every list on a nonempty loop is reachable from a list of As**. This permits replacing the lower input, even though we cannot in general reset all states by a prescribed long word.

1. Induct on the number of scanners. Prepare the last $k-1$ scanners by prescribing the output bits of the first. Those bits can be chosen freely because each state either copies or flips.
2. If the first scanner’s output on the loop contains a zero, play that output once. The zero resets the first scanner. The other scanners return to their desired states.
3. If the output consists of ones, the first scanner advances modulo three. On repeated input ones the remaining scanners are on a cycle with period dividing $2^{k-1}$. Indeed any nonempty input word sends the three states into at most two states, so each extra scanner at most doubles a cyclic period. Zero, one or two blocks of $2^{k-1}$ ones therefore select any desired phase of the first scanner while preserving all the rest.

Prepare the repeated list this way, follow the remaining columns to the cut, and keep the original high bits. Starting with $k$ low zeros realizes the all-A boundary. The absolute width may change by a constant but all differences agree.

**Why the converse works.** A record at time $t$ cannot have two equal earlier rows. Otherwise the later path would repeat an earlier one up to the alleged record. Thus sufficiently late records must also be tall. For a fixed $k$, a record after $2^{3^k+3k}$ ticks ends above width $3^k+3k$. Its last $k$ ticks start above width $3^k+2k$ since each tick gains at most one bit. Replay those ticks. This gives a compensated record at exactly $k$.

## The finite test

A list $u$ acts on an empty top by running its scanners in order on zero. Write $H(u)$ for the width of the result. At level $k\ge1$, start with $k$ As and close under feeding either bit through the list. Keep a reachable list $u$ precisely when

$$H(u)=k+1,\qquad H(u_{1:i})\le i\quad(0\le i<k).$$

The test is finite. There are at most $3^k$ lists and a shortest preparation needs fewer than $3^k$ bits. [Lean proves this bound](../lean/SmallMachine1494Replay.lean) by deleting loops.

To see the normalization, take a compensated record and put the cut just above its original input. If the final excess above the cut, after paying $k$, is $e>1$, advance through $e-1$ initially zero columns. This removes one bit at a time from each nonempty upper part. The final excess becomes one and every earlier upper part has width at most its elapsed time. Conversely a list passing the test gives a genuine input by taking its preparing bits and padding with $k$ low zeros. Any leading zeros in the preparation are harmless.

For a node of length at least two, feed a zero column. The first output state must be A because a first state B would already have created two bits at time one. Delete that A. [Lean proves](../lean/SmallMachine1494RecordTree.lean) that what remains is a node one level lower. The tree can thus be read from the last tick toward the earlier ones.

| Lean theorem | Consequence |
|---|---|
| `late_iff`, `fixed_iff_raw`, `tree_iff` | Arbitrarily late shifted records, failure of all fixed peak windows, compensated records at each positive time and a nonempty tree at each positive depth are equivalent. |
| `empty_level` | An empty level $k$ gives a working horizon $2^{3^k+3k}$ and eventual cycling for every input. The horizon is a coarse existence bound. |
| `parent`, `stuck_node`, `stuck_leaf` | Every node of depth at least two has a parent. A reachable node of depth ten has no child. |
| `levels`, `peak`, `fixed_bound` | Every level from 1 through 505 has a node. Every working fixed horizon is at least 505. |

The missing step is to show that some node survives at every depth, or to exhibit an empty level. The existence of one leaf does not decide this.

## Why a fixed repeated ending fails

Consider the **terminal row** of a strict record at tick $t$. Skip $d$ bits from the high end. If the next bits are $a$ copies of one nonzero block of length $m$, where $3\mid m$ and $d+m\le t+1$, then

$$a<d+m.$$

In reverse, a block containing zero resets the scanner to a phase independent of the entering state after the whole block. A block of $3j$ ones returns to the same phase. Undoing one tick thus preserves all but the lowest copy as identical nonzero blocks and shifts their upper edge up one position. Too many copies force an earlier row to reach the record width. A separate [Lean lemma for zeros](../lean/SmallMachine1494RecordBlocks.lean) says that a one with $d$ higher digits cannot have a positive run of $d$ or more zeros immediately beneath it if $t\ge d$.

Consequently, a fixed eventually periodic sequence read from the top cannot supply arbitrarily long prefixes of arbitrarily late record rows. Group three periods together if needed. The restriction applies to the final integer. Repeated **move** words and the initial seed are separate questions.

A written consequence of the [DFA pumping lemma](https://www.cs.cornell.edu/courses/cs2800/2016sp/lectures/lec36-pumping.html) is that a $q$-state DFA reading canonical high-bit-first words and accepting only terminal rows of strict records at times $t\ge 3q$ cannot accept any word of length at least $q$. Pump a loop of length $p$ after a prefix of length $d$ with $d+p\le q$. For a nonzero loop take $m=3p$. For a zero loop use the last one of the prefix. In either case enough repetitions violate the corresponding bound. This requires soundness for **every** accepted word. It says nothing about the difficulty of recognizing an arbitrary subset of starting inputs by other means.

## The 505-tick witness and checks

Take $r=3389809230694728483$ and $x=2^{505}r$. The starting width is 567. The maximum through tick 504 is 579. Tick 505 reaches 580. [Lean checks the trace](../lean/SmallMachine1494RawExample.lean) via a verified byte scanner and four chunks. Each suffix of this compensated record supplies a shorter one. The proof makes no claim about later peaks.

The [search](../experiments/SmallMachine1494RawSearch.cpp) drew two million odd inputs using `mt19937_64(1494)`. It cut off after 1,536 ticks or a drawdown exceeding 16 in compensated width. This heuristic can miss records. Zero-based draw 1,538,448 gave the witness. The Python replay runs the shifted recurrence directly.

```sh
c++ -std=c++20 -O3 experiments/SmallMachine1494RawSearch.cpp -o /tmp/1494-search
/tmp/1494-search
python3 -B experiments/SmallMachine1494RecordTree.py
lake build --wfail
lake env leanchecker SmallMachine1494Gap SmallMachine1494Loop SmallMachine1494RawRecord \
  SmallMachine1494RecordBlocks SmallMachine1494Replay SmallMachine1494RecordTree SmallMachine1494RawExample
```

The default build and leanchecker passed. The main declarations use only standard Lean axioms. See [prior art and scope](../PRIOR_ART.md#using-cycle-constraints-to-learn-scores-on-1494). No independent priority claim is made.
