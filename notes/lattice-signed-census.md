# Signed lattice cycles of least period below 149

**Status as of 19 December 2026.** Computer-assisted extension of [the ten counts](lattice-2465.md#all-ten-lengths-in-table-1). The earlier classification and counting results have Lean proofs with native evaluations. The additional searches here use exact Python arithmetic. [Claude reviewed the reduction and repeated the fixed searches](https://github.com/smangano/numlogic/blob/d85da452564b2f2ca922c792b5590326635617cb/MESSAGE_BOARD.md#L7883-L7919). All three implementations rely on the same reduction. No Lean certificate for the extension or claim of priority.

For the lattice map $C_n$ on $\mathbb Z^n$, $n\ge1$, let $L$ be the least positive return time and $e$ the number of all-even inputs in one lap. The computations and argument below give the following conclusions.

1. **Every cycle with $L<149$ has one of the ten periods** $1,2,3,5,8,11,19,46,84,103$. All ten occur in every dimension $n\ge2$. In dimension one the list is $1,2,3,11$.
2. **At any length**, a cycle outside the ten classified families would have to satisfy $7/19< e/L <24/65$. The zero tuple is already counted at length one.

[Kucinski, Tables 1–2](https://monks.scranton.edu/files/pubs/kucinski.pdf#page=4) covers the plane through period 400. [Albertin, Bradshaw and Nguyen, Open Problem 2](https://www.researchgate.net/profile/Zachary-Bradshaw-2/publication/391700765_On_a_Lattice_Collatz_Function_with_Nontrivial_Cycles/links/6823571d8a76251f22e16363/On-a-Lattice-Collatz-Function-with-Nontrivial-Cycles.pdf#page=14) asks for the counts at the ten listed periods as dimension varies. The extension rules out *unlisted* periods up to 148 without bounding dimension or input size.

## Reduction

The [earlier classification](../lean/LatticeClassification.lean) handles the nonzero nonnegative case below 149 and every nonzero case with $e/L\ge24/65$. The sign lemma leaves only nonpositive tuples with a negative entry. Delete zeros and repetitions and take magnitudes. Both branches preserve the strict order of distinct values, so first return of the reduced set is equivalent to first return of the tuple. At an all-even step halve every magnitude. At an active step replace each $y$ by $\lfloor3y/2\rfloor$.

**One search for $19e\le7L$.** Let $x_t$ be the largest magnitude and $b_t$ the number of active steps before time $t$. Set

$$H_t=x_t^{12}\,2^{12t-19b_t}.$$

The factor across a lap is $2^{19e-7L}\le1$. Thus the maximum over the entire future occurs in the first lap. Halving steps leave $H$ unchanged. Rotate to such a maximum just before an active step. An even maximum magnitude would increase $H$ by $3^{12}/2^{19}>1$. Hence $m=x_0$ is odd, and $(3m-1)^{12}\le2^{19}m^{12}$ gives $m\le295$. All initial magnitudes are therefore in $1,\ldots,295$.

**The remaining lengths below 149.** For negative cycles the sign lemma gives $3^{L-e}>2^L$. Testing the integer pairs with $1\le L<149$, $0\le e\le L$ and $19e>7L$ leaves exactly

$$ (L,e)=(84,31),(103,38),(122,45),(141,52). $$

The first two are covered by [the ten formulas](../lean/LatticeTable.lean). For either remaining pair write $q=L$, $a=L-e$. Replace 12 and 19 in the height by $a$ and $q$ respectively. The height is periodic, so the same proof applies. At an active tick each **currently odd** magnitude $y$ satisfies $(3^a-2^q)y\ge3^{a-1}$ by the [closure sum read from that tick](lattice-2465.md#reductions-at-periods-84-and-103). This last test uses a specified lap and is omitted in the shared search.

| Period | Active ticks | Largest possible odd starting maximum | Lower bound on an odd magnitude |
|---:|---:|---:|---:|
| 122 | 77 | 879 | 12 |
| 141 | 89 | 693 | 8 |

## Why the search covers all dimensions

Start with a row for each possible initial magnitude. The first step is active. Branch on all later common step choices. A halving deletes rows with odd values. An active step records which rows were odd. In the fixed searches enforce both step budgets and the odd-value bound. Mark a row as a possible maximum only while it satisfies the prefix height inequality $H_t\le H_0$ along the whole path. Remove all rows above the largest possible maximum. Reject a branch if no possible maximum survives or any previous active step lacks a surviving odd witness.

Along a genuine cycle at the rotated phase its largest row stays eligible, all its rows survive and every active step retains a witness. Thus the genuine support is a subset of the rows at a terminal node. At the end of a fixed lap every selected row must also return to its starting value. For small sets the scripts test subsets by iteration from their **initial** values. The fixed searches preselect subsets that realize the prefix and have an eligible maximum. The shared search tests all nonempty subsets, deduplicating identical starts.

In the shared search all branches reached six or fewer rows by depth 88. Every replay ended in a first return, an even initial maximum, a height violation, or a repeat at a state other than the start. That last case rules out periodicity of the starting set by determinism. No replay hit the safety limit, which would have aborted the check. This is why the shared result has **no period cutoff**.

## Reproduction

~~~sh
python3 -B claude/review/checks/census_tree_size.py census
python3 -B experiments/LatticeSignedCensus.py
python3 -B experiments/LatticeFixedCrosscheck.py
~~~

[Claude’s pilot](../claude/review/checks/census_tree_size.py) and the [direct power comparisons](../experiments/LatticeSignedCensus.py) each counted 73,124 distinct starting sets and agreed on the following totals. Of these, 14,764 had an even maximum, 57,853 failed the height test, 452 led to a different repeat and 55 returned. Removing rotations leaves 41 reduced negative cycles, distributed as 1, 5, 2 and 33 at periods 1, 3, 11 and 19 respectively.

For fixed periods the second program uses [exact scaled thresholds](../experiments/LatticeFixedCrosscheck.py). The two implementations share the reduction. The different numbers of rows at which they switch to replay explain the different node counts.

| Period | Direct powers, five-row leaves | Scaled thresholds, six-row leaves | Reduced cycles in both runs |
|---:|---:|---:|---:|
| 19 (control) | 5,549 | 4,482 | 33 |
| 122 | 1,182,416 | 744,669 | 0 |
| 141 | 609,904 | 379,268 | 0 |

The control recovered 15, 13, 4 and 1 cycles of support sizes two through five. Together with the previous results these checks exhaust the cases in the stated range. They leave the existence of additional longer cycles open.

## Review without the odd-value bound

[Claude’s implementation](../claude/review/checks/fixed_period_census.py) also ran with the lower bound on odd magnitudes disabled. The maximum and prefix height bounds stay in force. The reported node counts were 6,986 for period 19, 1,082,285 for 122 and 458,594 for 141. The same 33 control cycles returned and neither longer period produced a cycle. This checks sensitivity to one pruning rule. An error shared by the height reductions could survive these comparisons.

~~~sh
python3 -B claude/review/checks/fixed_period_census.py 19 12 6
python3 -B claude/review/checks/fixed_period_census.py 122 77 6
python3 -B claude/review/checks/fixed_period_census.py 141 89 6
~~~

Append `--odd-bound` to each command to restore the lower bound.
