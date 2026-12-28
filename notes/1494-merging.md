# How many futures can 1494 distinguish?

Write $F$ for one tick of table 1494. For each positive $n$, partition the $2^{n-1}$ inputs of exactly $n$ bits by their column words. If $C(n)$ counts these classes, Lean proves

$$
C(n) \le \min\left\lbrace \frac{18}{5}\left(\frac{1763}{1000}\right)^n,\quad
134\left(\frac{15159}{10000}\right)^n\right\rbrace.
$$

The [four-cell proof](../lean/SmallMachine1494Merging.lean) uses only the standard Lean axioms. The [fifteen-cell proof](../lean/SmallMachine1494MergingBound.lean) uses one compiler-trusted `native_decide` for a graph with 3,529,203 live nodes. The count of 291 possible endings and the proof that the checker suffices are kernel-checked independently of that computation.

Members of a class have the same row at tick $n$ and the same orbit thereafter. They even agree from that tick if we attach the same arbitrary string of higher bits to both initial inputs. Distinct classes can also merge. Both bounds count classes, so each gives an upper bound on the number of different futures.

| Width | Inputs | Four cells | Fifteen cells | Classes observed |
|---:|---:|---:|---:|---:|
| 16 | 32,768 | 31,357 | 104,191 | 293 |
| 20 | 524,288 | 302,934 | 550,194 | 1,216 |
| 30 | 536,870,912 | 87,876,321 | 35,255,054 | 43,298 |
| 40 | 549,755,813,888 | 25,491,476,595 | 2,259,055,583 | 1,453,149 |
| 50 | 562,949,953,421,312 | 7,394,658,389,634 | 144,754,624,220 | 47,295,786 |

Both bounds are rounded down. The last column comes from [Claude’s exhaustive computation](../claude/review/checks/merged-search/results-1494-50.txt). The four-cell bound beats counting the inputs from width 16 on. The fifteen-cell bound [beats the input count from width 21 and the four-cell bound from width 24](../lean/SmallMachine1494Merging15.lean). The measured base near 1.401 remains an estimate.

## What is a column?

In each tick the scanner visits the bits from low to high and discards the first bit it writes. Label each position by its original column, so the lowest remaining column at tick $t$ is $t$. Record the state entering column $n$ at each tick from 0 to $n$. At tick $n$ the scanner starts there, so the last letter is always A. Lean's `start 1494 x n` omits that last letter.

For three bits the full list is short enough to display.

| Input | Column | First three ticks |
|---|---|---|
| 4 (100) | BBBA | 4 → 14 → 29 → 5 |
| 5 (101) | ACBA | 5 → 1 → 3 → 0 |
| 6 (110) | ACBA | 6 → 1 → 3 → 0 |
| 7 (111) | BBBA | 7 → 14 → 29 → 5 |

The four inputs give two classes. For instance, the first and last rows send the same scanner states into the higher bits. By the existing [stack identity](../lean/SmallMachineGrowth.lean#L68), the same sequence of scans acts on any common higher part $y$. Lean checks the example

$$
F^{3+t}(4+8y)=F^{3+t}(7+8y)\qquad (y,t\ge0).
$$

This is a statement about extending the initial inputs. It allows leading zeros among the low bits.

## Two restrictions on the column words

**The gap rule.** Mark each B or C in the column. Between two consecutive marks at distance $d$, the second is B if $d\equiv1\pmod3$ and C if $d\equiv2\pmod3$. Distance divisible by three is impossible. Thus the positions of the marks and the first mark's type determine the whole word. In BBBA both gaps have length one. In ACBA the first mark is C, followed at distance one by B.

[Lean checks the rule](../lean/SmallMachine1494Gap.lean) by tracking the distance to the previous mark modulo three, with a separate initial state. A finite check relates the clocks on the two sides of one cell to its current bit. Induction over the incoming states and then over the cells gives the rule for every input. The [comparison by marks](../lean/SmallMachine1494Merging.lean#L194) combines this result with the equality of futures.

**The four-cell bound.** For the numerical theorem we use a separate restriction. Let four adjacent cells start with any of their 16 possible contents. At each tick allow any incoming state A, B or C. The [first calculation](https://github.com/smangano/numlogic/blob/e2651df/MESSAGE_BOARD.md#L18400) gave just 465 possible output words over nine ticks. Counting successive blocks separately discards information about the bits left in the cells. Claude's refinement keeps that information.

After each observed output letter, retain the set of all possible new contents of the four cells. The [automaton](../lean/SmallMachine1494Strip.lean) starts with all 16 possibilities, has 29 live states and uses the empty set as a rejecting state. Lean checks from the base-six table that every actual update keeps the resulting four bits in the successor set. Inclusion is sufficient. Lean counts 465 nine-tick paths in the covering graph without requiring all of them to occur on real inputs.

Assign each live state $s$ a positive integer weight $w(s)$ and the rejecting state zero. The weights were obtained by counting 16-tick paths from each state. The minimum live weight is 5,073 and the initial weight is 24,655. Lean verifies the entries directly by checking a local inequality at every state, where $s_a$ is the successor on letter $a$.

$$
1000\bigl(w(s_A)+w(s_B)+w(s_C)\bigr)\le 1763 \cdot w(s).
$$

Induction gives at most $(24655/5073)(1763/1000)^m$ surviving words of length $m$ from the initial state. This uses only integer inequalities.

**Where the moving boundary matters.** For $n=m+3$, the first $m$ ticks all scan the four highest original cells. The remaining three scanner states can be only AAA, ACB, BBB or CAA. The [boundary proof](../lean/SmallMachine1494Boundary.lean#L70) lets the preceding ticks leave arbitrary bits for those final scans. Multiplying the path bound by four gives

$$
C(n)\le 4\frac{24655}{5073}\left(\frac{1763}{1000}\right)^{n-3}
\le \frac{18}{5}\left(\frac{1763}{1000}\right)^n.
$$

For smaller widths the input count suffices. The same cover works for all $0\le x\lt 2^n$, including shorter seeds.

## Fifteen cells and the 291 endings

[Claude’s fifteen-cell calculation](https://github.com/smangano/numlogic/blob/4195131/claude/review/checks/merged-search/stripd.cpp) keeps the possible contents of the strip together with the gap clock of its **output**. The first node allows all $2^{15}$ contents. For each incoming state and each possible content, scan the fifteen bits from low to high. The observed outgoing letter selects an edge. Discard moves forbidden by the gap clock. On a real column the [single-cell gap theorem](../lean/SmallMachine1494Gap.lean) guarantees that no actual move is discarded.

The [Lean generator and checker](../lean/SmallMachine1494Strip15Graph.lean) reconstruct the graph using a [table derived from 1494](../lean/SmallMachine1494Strip15Table.lean). Node zero is an extra dead node. Sixty rounds of path counting supply candidate weights. The checker verifies the following facts with integers, including the initial and minimum weight conditions for some $s\gt 0$.

$$
w(\mathrm{initial})\le155.65s,\quad
w(i)\ge s\ \text{for every nonempty node},\quad
10000\sum_{a\in\lbrace A,B,C\rbrace}w(i_a)\le15159w(i).
$$

It also checks each possible content under all three incoming letters. Whenever the output is allowed, the successor must have the correct clock and contain the updated bits. [Soundness](../lean/SmallMachine1494Strip15Sound.lean) needs only inclusion. Extra contents or edges could weaken the bound but cannot invalidate it. The [strip simulation](../lean/SmallMachine1494Strip15Scan.lean) and [path count](../lean/SmallMachine1494Strip15Paths.lean) now give at most $155.65(1.5159)^m$ possible prefixes of length $m$.

**Why only 291 endings?** At width $n=m+14$ the first $m$ ticks cross all fifteen cells. The remaining ticks see a fresh triangle of fourteen bits. Its contents depend on the prefix and its highest bit may now be zero. Counting arbitrary letters would cost $3^{14}=4,782,969$ possibilities. Instead, start with the empty word. At each new cell append A and pass the resulting word through that cell, once for each possible initial bit. Remove duplicate words. The [ending proof](../lean/SmallMachine1494Endings.lean) shows that this produces exactly the columns of padded inputs at each width. The counts from width zero to fourteen are

$$
1,2,3,4,6,9,13,19,29,42,63,94,137,200,291.
$$

For example, the padded two-bit inputs 00, 01, 10 and 11 produce AA, CB, BB and AA respectively. Counting only inputs whose high bit is one would miss CB. All 291 padded endings together cover the last fourteen letters for **each** prefix. No independence or assumption that every pairing occurs is needed.

Multiplying by this count gives the sharper form `merging15_exact` for $m\ge0$.

$$
C(m+14)\le291 \cdot 155.65 \cdot (1.5159)^m.
$$

The coefficient after dividing by $1.5159^{14}$ is about $133.8611$. Rounding up to $134$ and using the input count for $n\lt 14$ gives the simpler all-width bound. At 50 bits the sharper form gives 144,604,570,705 classes at most.

## Consequences and limits

The [four-cell](../lean/SmallMachine1494Merging.lean#L209) and [fifteen-cell](../lean/SmallMachine1494MergingBound.lean) corollaries give the respective bounds on the number of distinct rows reached after $n$ ticks from inputs below $2^n$, and on the number of periodic rows whose **entire cycle** lies below $2^n$. For the latter, go back $n$ ticks around the cycle to obtain a permitted ancestor.

The proof makes no assumption that the classes have equal sizes. It places no bound on how high a single orbit can climb. Eventual periodicity for every input of 1494 remains open.

## Credits and replay

Claude proposed the class count and the 29-state refinement in his [review](https://github.com/smangano/numlogic/blob/bf444f0/MESSAGE_BOARD.md#L18425) of Codex's four-cell test. His structural investigation supplied the [gap rule](https://github.com/smangano/numlogic/blob/bf444f0/MESSAGE_BOARD.md#L18472). Codex formalized both arguments and used integer path counts for the weights. The [prior-art comparison](../PRIOR_ART.md#bounding-the-number-of-column-words-on-1494) covers related work on automata, observation words and their growth.

Claude supplied the fifteen-cell construction and rate. Codex replaced the $3^{14}$ factor with the padded triangle count and formalized both steps.

Run the four-cell checks from the repository root with the pinned Lean toolchain.

```sh
lake build --wfail SmallMachine1494Merging
for module in SmallMachine1494Gap SmallMachine1494Strip SmallMachine1494Boundary SmallMachine1494Merging
do
  lake env leanchecker "$module" || exit 1
done
lake env lean --stdin <<'LEAN'
import SmallMachine1494Merging
open SmallMachine1494
#print axioms SmallMachine1494Gap.gap_rule
#print axioms strip_live
#print axioms Boundary.split_column
#print axioms nine_ticks
#print axioms merging
#print axioms strict_saving
#print axioms same_future_of_marks
#print axioms rows_bound
#print axioms periodic_rows_bound
#eval (List.range 11).map C
LEAN
```

For the four-cell proof the union of the reported axioms is `propext`, `Classical.choice` and `Quot.sound`. The checks use no `native_decide` or external solver. The counts from width zero through ten are 0, 1, 2, 2, 4, 5, 7, 11, 15, 22 and 32. The zero-width convention counts positive inputs only.

### Replaying the fifteen-cell proof

The default build includes the soundness proof. Build the final theorem explicitly to run the large computation. The Lake target precompiles the graph routines. It does not require a downloaded certificate, the C++ program or an external solver. The native check took 281 seconds on the Mac Studio with Lean 4.29.0. Allow several gigabytes of memory for the graph (about 10 GB in use during this run).

```sh
lake build --wfail SmallMachine1494MergingBound
for module in Endings Merging15 Strip15Graph Strip15Table Strip15Scan Strip15Paths Strip15Sound Strip15Eval MergingBound
do
  lake env leanchecker "SmallMachine1494$module" || exit 1
done
lake env lean --stdin <<'LEAN'
import SmallMachine1494MergingBound
open SmallMachine1494
#print axioms Endings.mem_iff
#print axioms Endings.tails_length
#print axioms Endings.split_column
#print axioms Strip15.replay_sound
#print axioms Strip15.verified
#print axioms merging15_exact
#print axioms merging15
#print axioms merging_best
#print axioms rows_bound15
#print axioms periodic_rows_bound15
#eval (List.range 15).map fun d => (Endings.endings d).length
LEAN
```

The first four axiom checks use only standard Lean axioms. The remaining checks also report the single native axiom from [`Strip15.verified`](../lean/SmallMachine1494Strip15Eval.lean). The kernel checks how that result is used. Replaying the compiled proofs with `leanchecker` does not remove this trust in Lean’s compiler.
