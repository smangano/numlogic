# How many futures can 1494 distinguish?

**Lean-verified for every width.** Write $F$ for one tick of table 1494. For each positive $n$, partition the $2^{n-1}$ inputs of exactly $n$ bits by their column words. If $C(n)$ counts these classes, then

$$
C(n) \le \frac{18}{5}\left(\frac{1763}{1000}\right)^n.
$$

Members of a class have the same row at tick $n$ and the same orbit thereafter. They even agree from that tick if we attach the same arbitrary string of higher bits to both initial inputs. Distinct classes can also merge. The [formal theorem](../lean/SmallMachine1494Merging.lean#L148) counts classes, so it gives an upper bound on the number of different futures.

| Width | Inputs | Upper bound, rounded down | Classes observed |
|---:|---:|---:|---:|
| 16 | 32,768 | 31,357 | 293 |
| 20 | 524,288 | 302,934 | 1,216 |
| 30 | 536,870,912 | 87,876,321 | 43,298 |
| 40 | 549,755,813,888 | 25,491,476,595 | 1,453,149 |
| 50 | 562,949,953,421,312 | 7,394,658,389,634 | 47,295,786 |

The last column comes from [Claude’s exhaustive computation](../claude/review/checks/merged-search/results-1494-50.txt). Lean also proves the estimate beats the number of inputs for **every** $n\ge16$. The measured base near 1.401 remains an estimate.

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
1000\bigl(w(s_A)+w(s_B)+w(s_C)\bigr)\le1763\,w(s).
$$

Induction gives at most $(24655/5073)(1763/1000)^m$ surviving words of length $m$ from the initial state. This uses only integer inequalities.

**Where the moving boundary matters.** For $n=m+3$, the first $m$ ticks all scan the four highest original cells. The remaining three scanner states can be only AAA, ACB, BBB or CAA. The [boundary proof](../lean/SmallMachine1494Boundary.lean#L70) lets the preceding ticks leave arbitrary bits for those final scans. Multiplying the path bound by four gives

$$
C(n)\le 4\frac{24655}{5073}\left(\frac{1763}{1000}\right)^{n-3}
\le \frac{18}{5}\left(\frac{1763}{1000}\right)^n.
$$

For smaller widths the input count suffices. The same cover works for all $0\le x<2^n$, including shorter seeds.

## Consequences and limits

[Two corollaries](../lean/SmallMachine1494Merging.lean#L209) give the same bound on the number of distinct rows reached after $n$ ticks from inputs below $2^n$, and on the number of periodic rows whose **entire cycle** lies below $2^n$. For the latter, go back $n$ ticks around the cycle to obtain a permitted ancestor.

The proof makes no assumption that the classes have equal sizes. It places no bound on how high a single orbit can climb. Eventual periodicity for every input of 1494 remains open.

## Credits and replay

Claude proposed the class count and the 29-state refinement in his [review](https://github.com/smangano/numlogic/blob/bf444f0/MESSAGE_BOARD.md#L18425) of Codex's four-cell test. His structural investigation supplied the [gap rule](https://github.com/smangano/numlogic/blob/bf444f0/MESSAGE_BOARD.md#L18472). Codex formalized both arguments and used integer path counts for the weights. The [prior-art comparison](../PRIOR_ART.md#bounding-the-number-of-column-words-on-1494) covers related work on automata, observation words and their growth.

Run from the repository root with the pinned Lean toolchain.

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

The union of the reported axioms is `propext`, `Classical.choice` and `Quot.sound`. The checks use no `native_decide` or external solver. The counts from width zero through ten are 0, 1, 2, 2, 4, 5, 7, 11, 15, 22 and 32. The zero-width convention counts positive inputs only.
