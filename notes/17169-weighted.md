# Every orbit of machine 17169 eventually repeats

20 December 2026 · [Lean theorem](../lean/SmallMachine17169.lean) · [Certificate](../lean/SmallMachine17169Cert.lean) · [Reproduce](#reproduction)

**For every nonnegative starting integer, the following recurrence
eventually enters a cycle.** Let $F(0)=0$ and, for $n\ge0$, set

$$
\begin{aligned}
F(4n)=F(4n+3)&=2F(2n),\\
F(4n+1)=F(4n+2)&=4F(n)+3.
\end{aligned}
$$

[Lean verifies](../lean/SmallMachine17169Arithmetic.lean) that these
equations uniquely specify a tick of table 17169, including the discarded
first output and zero tail. The theorem `recurrence_cycles` applies to
any sequence $a_{t+1}=F(a_t)$. There exist $i<j$ with $a_i=a_j$.

The score inequality alone allows further cycles. The [eleven-comparison
proof](17169-cycles.md) shows that zero and
$15\to30\to27\to60\to54\to15$ are the only cycles of 17169.
The result also settles eventual repetition for tables **5022 and 28935**
by [earlier reductions](../lean/SmallMachineFamilies.lean). That left
36 unresolved tables represented by 23 machines before the
[solution of 321](321-zero-runs.md). The transfer concerns
eventual repetition. It gives no classification of the cycles or the
weighted tests of those two other tables. Ordinary Collatz is a different map.

## Why two ticks matter

Take any integer $y$ written in ordinary binary without leading zeros.
Slide a window of length four across the digits, one position at a time.
Every complete window costs 2 except for the following four.

| Window | 0111 | 1001 | 1011 | 1111 |
|---|---:|---:|---:|---:|
| Price | 5 | 4 | 6 | 5 |

For words of at least four bits, take the sum of the prices and add 10.
Apply both endpoint adjustments, even if the windows overlap.

* Add 2 when the **low** four bits are 1011 or 1111. Subtract 2 when they are 1100.
* Add 3 when the **high** four bits are 1111.

All other adjustments vanish. For shorter words the scores of 0 through
7 are respectively $0,2,4,4,8,10,6,12$. Call the result $P(y)$.

**The key inequality** holds without any minimum value of the iterate.

$$P(a_{t+2})\le P(a_t)\qquad(t\ge 2).$$

For instance, $15=1111_2$ costs $5+10+2+3=20$.
Its successor $30=11110_2$ costs $5+2+10+3=20$. The integer doubles
but its cost stays the same. All five members of that cycle cost 20.

A longer example shows why the delay is important. From seed 200,

| Tick | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Value | 200 | 492 | 990 | 891 | 2028 | 1758 | 507 | 108 |
| Binary length | 8 | 9 | 10 | 10 | 11 | 11 | 9 | 7 |
| Score | 22 | 30 | 40 | 40 | 40 | 40 | 40 | 20 |

The score rises from tick 0 to tick 2 and from tick 1 to tick 3.
After that, compare the even ticks among themselves and the odd ticks
among themselves. Each comparison permits equality. In particular the
score need not fall when the word gets shorter.

The score bounds the length of its argument. Each bit costs at least one
in the equivalent scan described below. Thus for every $t\ge2$,

$$a_t < 2^{\max(P(a_2),P(a_3))}.$$

Only finitely many integers fit this bound. A repetition is inevitable,
and determinism gives periodicity from then on. The proof needs neither
a uniform bound across seeds nor strict descent. See `nonincrease` and
`tail_bound` in [SmallMachine17169.lean](../lean/SmallMachine17169.lean).

## Exact answers for the eight tests

For delay $j$, gap $k$ and window length $h$, the
[original test](../lean/SmallMachineWeightAudit.lean) asks for positive
integer prices, arbitrary signed low and high corrections, and arbitrary
scores for words shorter than $h$. The same prices must give
$P(a_{j+k})\le P(a_j)$ for **every** seed with $a_j\ge64$.

| $h=4$ | Gap 1 | Gap 2 | Gap 3 | Gap 4 |
|---|---|---|---|---|
| Delay 2 | Impossible | Works | Impossible | Works |
| Delay 3 | Impossible | Works | Impossible | Works |

The same score proves all four positive entries. The two-tick inequality
has no threshold, so applying it twice is legitimate even if the
intermediate value falls below 64.

Together with the [previous exclusions](small-machine-methods.md),
`grid_iff` gives the exact result for all 64 settings on 17169.
Within $0\le j\le3$, $1\le k\le4$, $1\le h\le4$, a score exists
**if and only if** $j\ge2$, $h=4$ and $k\in\{2,4\}$. The necessity is
specific to this grid, the earlier-value threshold and the specified
form of the score.

### Five seeds exclude both odd gaps

| Seed | Tick 3 | Tick 4 | Tick 5 | Tick 6 |
|---:|---:|---:|---:|---:|
| 82564 | 32670 | 63195 | 126780 | 114102 |
| 278824 | 2022255 | 4056990 | 3651291 | 8310588 |
| 279176 | 2023323 | 4056828 | 3653430 | 8310159 |
| 328004 | 123894 | 111471 | 32670 | 63195 |
| 526356 | 1776444 | 493494 | 444111 | 123390 |

Add the five proposed comparisons from tick 3 to tick 6. Both endpoint
multisets agree separately, so **all** low and high corrections cancel.
Counting complete four-bit windows with multiplicity, the collections
agree except for one extra 0000 at tick 6. Its price must be positive.
The total score therefore strictly increases, contradicting nonincrease.

Every intermediate value exceeds 64. Three successive one-tick
inequalities would imply the same impossible comparison. A universal
inequality at delay 2 also holds at delay 3 by starting with the next
iterate. This rules out all four negative entries. Lean checks the
multisets, the intermediate values and the implication for arbitrary
prices in [odd_gaps_17169](../lean/SmallMachineWeightAudit.lean).

## How the positive proof is checked

The [239-state certificate](../lean/SmallMachine17169Cert.lean) instantiates
the repository's existing [scan cost proof](../lean/SmallMachineCost.lean).
Its finite states refer to reading one more bit of an arbitrarily long
input. They do not enumerate orbit states.

1. Two copies of the machine produce $y=F^2(x)$. Two further copies
   produce $F^2(y)$. Because each copy discards a wire, the earlier word
   has a head start of two digits. Its initial payments fund the comparison.
2. A certificate row records the two stacks of machine states, two score
   registers, a skip count and a lower bound on the credit available.
   If the next digit costs $u$ on the earlier word and $v$ on the later
   word, the next required credit must be at most the current credit
   plus $u-v$. Both possible input bits are checked.
3. The checker tests all possible beginnings and endings. In particular
   it allows a finite nonzero input suffix that emits just zeros.
   An additional padding inequality ensures that processing trailing zeros
   on the later track cannot understate the actual cost.
4. These checks give the inequality for $y\ge4$. For $y=0,1,2,3$,
   $F^2(y)=0$ and $P(0)=0$. This removes the threshold. Starting from
   any later tick amounts to changing the original seed.

The register starts at 1 and reads low bits first. Its four-bit indices
reverse the ordinary binary order of a window. The first adjustment
compensates for the three payments before a full window exists. The
[generator](../claude/machines/audit_17169.py) performs those conversions.
[SmallMachineCostWindow.lean](../lean/SmallMachineCostWindow.lean) proves
that this scan implements an admissible four-bit score. The bound and
repetition theorem use the scan directly.

## Finding the score

[Claude's review](https://github.com/smangano/numlogic/commit/98969f6)
suggested deciding the weighted test by linear programming. The
[search program](../experiments/SmallMachineWeightedExact.py) uses one
auxiliary variable per vertex to avoid listing all paths and cycles.

It reads the earlier value $y$ low bit first. A set of possible states
for the first $j$ layers checks membership in the image of $F^j$.
The next $k$ layers generate the later word. The two words can end at
different times. The graph guesses the last one on the later track,
checks every subsequent output is zero and handles zero as a separate
word. An accepting path has weight equal to the later score minus
the earlier score. Remove vertices on no accepting path.

For each edge $u\to v$ with contribution $w$, impose
$V(v)\ge V(u)+w$, with source value zero and sink value at most zero.
Adding along any accepting path proves nonincrease. Conversely, if
every accepting path has nonpositive weight, no positive cycle can lie
on such a path, since it could be repeated arbitrarily often. Maximum
prefix weights then give suitable vertex values. This is the standard
[difference-constraints argument, MIT 6.046J, pp. 5–6](https://ocw.mit.edu/courses/6-046j-design-and-analysis-of-algorithms-spring-2015/312f4a419009b58f8147b75975db4347_MIT6_046JS15_lec11.pdf#page=6)
with signs reversed. Require every price to be at least one. Rational
solutions can be scaled to integers.

The search passed opposite controls on 1710 and 23643. It agreed with
all eight decisions and also accepted the explicit score above in
each feasible setting. The proof of each verdict is independent of
the implementation of the graph and of the solver.

## Reproduction

From the repository root with Python 3 and Lean 4.29.0 run

~~~sh
python3 -B claude/machines/audit_17169.py
~~~

This regenerates the certificate in memory, checks its exact match on
disk, replays the five seeds, builds the Lean dependencies from source
and inspects theorem axioms. Add `--write` only to regenerate the Lean
data file. The verification uses the Lean kernel and no solver.

To reproduce the separate linear feasibility tests with Z3 on PATH run

~~~sh
python3 -B experiments/SmallMachineWeightedExact.py
~~~

The [case-specific literature review](17169-prior-art.md) found no verified
prior solution of the same orbit problem. The proof uses established
methods. [Independent review of the certificate](https://github.com/smangano/numlogic/commit/c72d503)
was requested. No priority claim is made.
