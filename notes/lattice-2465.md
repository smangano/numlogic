# No lattice Collatz cycle has all-even fraction 24/65

**Computer-assisted result, 18 December 2026.** For the map $C_n$ of [Albertin, Bradshaw and Nguyen, §5, Open Problem 1, p. 14][ABN], no cycle in $\mathbb Z^n$ has exactly $24/65$ of its ticks all-even, for any positive finite $n$ or any period. The proof combines the reduction below with an [exhaustive integer check](../experiments/LatticeAllDimensions.py). A [second implementation](../claude/review/checks/h_tree_pilot.py) agrees for every starting maximum. The [Lean proof](#lean-verification) independently verifies the reduction and evaluates a third search using `native_decide`. The [classification and counting results](#periods-and-counts-in-every-dimension) below use a separate Lean sweep. External peer review remains outstanding.

[ABN, Proposition 8, pp. 9–10](https://www.researchgate.net/profile/Zachary-Bradshaw-2/publication/391700765_On_a_Lattice_Collatz_Function_with_Nontrivial_Cycles/links/6823571d8a76251f22e16363/On-a-Lattice-Collatz-Function-with-Nontrivial-Cycles.pdf#page=9) already gives the numerical cutoff $m'<1193$ for a least odd coordinate in the plane. Our proof applies the product bound to the **maximum** at a chosen phase, keeps the height inequality for every subsequent prefix, and checks all dimensions together. See also [the scalar cycle estimate, Eq. (7)](https://arxiv.org/pdf/0907.3086#page=2).

The entire tuple shares one branch at each tick.

* **E** applies when every coordinate is even. Halve all coordinates.
* **A** applies when at least one is odd. Send each $x$ to $(3x+(x\bmod 2))/2$, using remainders 0 and 1. Even coordinates also undergo this branch.

One sequence of branch choices describes many tuples at once. We keep every possible starting coordinate compatible with the E ticks. Their union must still supply an odd coordinate at each A tick. This lets us check every dimension in a single search.

## A bounded starting phase

A target cycle has length $L=65k$ with $41k$ active ticks for some $k\ge1$. Around the cycle each coordinate satisfies

$$
(2^{65k}-3^{41k})x=B,\qquad B\ge0.
$$

Indeed each tick has multiplier 1 or 3 in the numerator and adds 0 or 1 before division by 2. Since $2^{65}>3^{41}$, all coordinates are nonnegative. Keep just one copy of each positive value. Zero stays zero and copies stay equal, so this preserves the decisions. At least one positive value remains. Both updates preserve strict order on their domains, so the greatest starting coordinate always stays greatest.

Write $x_t$ for the maximum and $a_t$ for the number of A ticks in the first $t$ steps. The quantity

$$
H_t=x_t^{41}2^{41t-65a_t}
$$

is periodic since $41L=65a_L$. Rotate the cycle to a minimum of $H$. Skip any initial E ticks, which preserve $H$, to begin at A. Restart the counters there and set $m=x_0$. Then $H_t\ge m^{41}$ on **every** prefix. The first tick requires

$$
(3m+(m\bmod 2))^{41}\ge 2^{65}m^{41}.
$$

Thus $m$ is odd. Since $(3+1/m)^{41}$ decreases and the test passes at 1191 and fails at 1193, only 596 maxima need checking. The earlier [bound of 867](lattice-coordinate-covers.md) uses a different rotation and plays no role here.

## Which branch choices can a tuple realize?

Start with all labels $1,\ldots,m$, each at its own value. A candidate is a subset containing $m$. A surviving label retains its original identity even as its value changes.

1. Try A if some surviving value is odd. Record which labels are odd and update all values. Reject if the new $H$ is below $m^{41}$.
2. Independently try E if the maximum is even. Remove every label whose current value is odd and halve the rest. Reject if any earlier A has lost all of its odd witnesses. The value of $H$ is unchanged.

**Why this is exact.** Every candidate realizing the prefix survives every deletion, since every coordinate must be even on E. Its own odd witnesses remain on every A. Conversely the entire set of survivors realizes the prefix. Each member is even at every E and together they witness every A. Each label follows its recorded values because a fixed branch acts on each coordinate separately. The test on $H$ depends only on the mandatory maximum. A target cycle at the chosen phase therefore always has a branch to follow.

**When to stop.** At time $t$ compare the values of all surviving labels with the values of those same labels at each earlier time $s<t$. If they agree, the survivors at $s$ give a genuine cycle. Every subset realizing the prefix also has identical states at $s$ and $t$, and hence repeats the same decisions forever from $s$. For an orbit already periodic, that segment must have the orbit's fraction even if it contains several least periods. Check

$$
65(a_t-a_s)=41(t-s)
$$

and stop this branch either way. Comparing just the maximum would be insufficient.

For example, the labels $(1,2,3)$ first reach $(8,12,18)$ at tick 4 and return to it at tick 12. The intervening word is EAAAAAEE. Its all-even fraction is $3/8$. Comparing only to the initial tuple would miss this return.

## Why the search finishes

On an infinite branch the remaining labels eventually stabilize because there are finitely many to delete. With no repeated tuple, their maximum must tend to infinity, since bounded boxes contain finitely many such tuples. There must be infinitely many A ticks, since a positive integer cannot be halved indefinitely.

On the other hand, multiplying the successive maximum updates and using $H_t\ge m^{41}$ gives, for $a_t>0$,

$$
\frac1{a_t}\sum_{\substack{0\le j<t\\ j\text{ active}}}
\log\left(1+\frac{x_j\bmod2}{3x_j}\right)
\ge \frac{65}{41}\log 2-\log 3>0.
$$

If $x_j$ tends to infinity, the terms tend to zero and so do their averages. This contradiction rules out an infinite branch. A finitely branching tree without an infinite branch is finite. The computation below also confirms exhaustion directly, without assuming any period or depth limit.

## Exhaustive check

The [integer implementation](../experiments/LatticeAllDimensions.py) stores a bit mask for each label, one bit per A. After each E, their bitwise union must cover every previous A. It stores a separate trajectory for each label, compares powers as integers and directly replays every closed segment using the tuple rule. A resource failure aborts the run.

| Quantity | Result |
| --- | ---: |
| Odd starting maxima | 596 |
| Expanded prefixes, including roots | 39,735,883 |
| Repeat leaves replayed separately | 1,136 |
| Repeat leaves with all-even fraction $24/65$ | **0** |
| Largest tree | 710,997 expanded prefixes at $m=31$ |
| Greatest depth of an expanded prefix | 2,293 at $m=57$ |

Thus every possible representative has been accounted for. **There is no target cycle.** Depth 2,293 describes the computation. A child that fails a test or closes a segment is never expanded.

As controls we reran the same procedure with $65,41$ replaced by $5,3$, $8,5$ and $46,29$ respectively, recomputing the bound each time. The two programs gave 1, 18 and 14 reports for the all-even fractions $2/5$, $3/8$ and $17/46$. Several reports can refer to the same cycle.

### Reproduction

From the repository root, using Python 3.10 or later and adjusting the worker count as needed, run

~~~sh
python3 -B experiments/LatticeAllDimensions.py --jobs 8 > /tmp/lattice-exact.csv
cmp experiments/LatticeAllDimensions.csv /tmp/lattice-exact.csv
~~~

[Claude's first program](../claude/review/checks/h_tree_pilot.py) keeps sets of witnesses per tick and uses logarithms with exact fallback near equality. The proof uses the integer implementation. To compare the [596 rows](../experiments/LatticeAllDimensions.csv) with the first program, run

~~~sh
python3 -B claude/review/checks/h_tree_pilot.py --validate
python3 -B - <<'PY'
import csv
from claude.review.checks.h_tree_pilot import explore

with open("experiments/LatticeAllDimensions.csv") as src:
    rows = [tuple(map(int, row)) for row in list(csv.reader(src))[1:]]
if [row[0] for row in rows] != list(range(1, 1192, 2)):
    raise RuntimeError("Missing or duplicated maximum")
for m, *expected in rows:
    ok, size, depth, repeats, hits = explore(m, 20_000_000)
    if not ok or hits or [size, depth, repeats] != expected:
        raise RuntimeError((m, ok, size, depth, repeats, hits))
print("All 596 trees agree.")
PY
~~~

## Lean verification

The [final theorem](../lean/Lattice2465.lean) quantifies over the original signed integer tuples. For any finite dimension, any starting tuple and any positive return time, it states

~~~lean
theorem no_24_65 {n : Nat} (z : Fin n → Int) (p : Nat)
    (hp : 0 < p) (closed : orbit z p = z) : 65 * evenCount z p ≠ 24 * p
~~~

[The map and counter](../lean/Lattice2465Integer.lean) apply the branch chosen by the **whole** tuple and count input times from 0 through $p-1$. In particular $(-3,4)$ maps to $(-4,6)$. The proof allows repeated coordinates, zeros, negative inputs and multiples of a least period.

### Why a finite check suffices

[The phase proof](../lean/Lattice2465Phase.lean) gives an active first tick, the upper bound 1191 and the height inequality on every prefix. It needs no logarithms. [The Lean search](../lean/Lattice2465Search.lean) tests every maximum from 0 through 1191, including the even values. It starts with one row for every value from 0 through that maximum. The same row may represent several equal entries.

[The soundness proof](../lean/Lattice2465Sound.lean) proceeds by induction on the available number of steps. If a node still represents a target cycle, at least one child must still represent it. The [mask lemma](../lean/Lattice2465Masks.lean) ensures no actual A tick can lose its last witness. Running out of steps returns false. Thus the checker cannot certify a maximum with a target cycle, **whatever the fuel**. For this instance 2,300 steps suffice. This proof does not need the separate infinite-branch argument above.

Lean also simplifies the repeat test. An inspection of the Python run suggested saving the tuple at tick 100. Lean saves that value in each surviving row and tests for equality to it only at ticks 101 through 164. Every real coordinate, including any duplicate, is still represented by a row with the correct saved value. A match implies a return of the whole tuple after 1 to 64 steps. The [return lemma](../lean/Lattice2465Repeat.lean) forces that interval to have the target fraction, impossible since 24 and 65 are coprime. If the checkpoint missed an essential return, the checker could fail. Its success verifies that this one checkpoint suffices. The Python node counts above describe a different traversal and are never inputs to Lean.

### Rebuild and trust boundary

With the pinned Lean 4.29 toolchain and Python 3.10 or later, run

~~~sh
python3 -B paper/check-lattice-2465.py --jobs 8
~~~

The [build script](../paper/check-lattice-2465.py) compiles both proof families in a fresh temporary directory, checks the reported axioms and runs Lean's declaration replay tool. It does not read the CSV or either Python search program. Use `--only exclusion` to run just the original proof. The [kernel tests](../lean/Lattice2465Checks.lean) include a mixed-sign step, the $3/8$ control, loss of an odd witness, failure with one step too little, success with enough fuel and a complete search at maximum 3.

* The kernel checks `exclusion_of_sweep` with only `propext`, `Classical.choice` and `Quot.sound`. Its sole computational hypothesis is `sweep = true`.
* [The full evaluation](../lean/Lattice2465Eval.lean) establishes that hypothesis with `native_decide`. The final theorem therefore also depends on the generated axiom `Lattice2465.exhaustive._native.native_decide.ax_1_1`, whose type is `decide (Lattice2465.sweep = true) = true`. This step trusts the Lean compiler and runtime, including parallel evaluation via `Task.spawn` and the exact large-integer operations used for powers and shifts (GMP on the verification machine). Declaration replay accepts that axiom. It does not independently recompute the entire search inside the kernel.

## Periods and counts in every dimension

**Status.** The [Lean classification and counts](#how-lean-verifies-the-classification-and-counts) accompany the written argument and Python checks. The negative case is kernel-checked, including period 46. We count single periodic orbits, identified up to permutation of coordinates as suggested in [ABN, §5, Open Problem 2][ABN]. Each period below means the least period.

### A single run covers a range of frequencies

Let $L$ be the period of a nonzero orbit, $a$ the number of active ticks and $e=L-a$. Suppose $e/L\ge24/65$. Then $65a\le41L$ and $3^a<2^L$, so the same affine argument as above forces all entries to be nonnegative. The key change is

$$
H_{t+L}=2^{41L-65a}H_t\ge H_t.
$$

A minimum during the first lap is still a minimum over the whole future. The same first-step bound and prefix inequalities therefore apply. The first Lean search stops at returns at distance at most 64. To identify the actual cycles, we recorded the repeat segments in Python and strengthened the Lean search.

| Segment length | A ticks | E ticks | Repeat leaves | Reduced orbits by number of distinct positive entries |
| ---: | ---: | ---: | ---: | --- |
| 2 | 1 | 1 | 487 | 1 singleton |
| 5 | 3 | 2 | 149 | 1 pair |
| 8 | 5 | 3 | 423 | 5 pairs, 11 triples, 6 quadruples, 1 quintuple |
| 46 | 29 | 17 | 77 | 1 pair |

Every segment length is coprime to its active count. The period of any compatible orbit divides the segment length and must be a multiple of the denominator of its frequency in lowest terms. Thus its least period equals the segment length.

Conversely any nonzero nonnegative cycle has $3^a<2^L$ by applying the closure equation to a coordinate that is odd at some tick. Hence $e/L>1-\log_3 2$. We have

$$
\frac{31}{84}<1-\log_3 2<\frac{24}{65},
\qquad 24\cdot84-31\cdot65=1.
$$

If $31/84<e/L<24/65$, the identity $L=65(84e-31L)+84(24L-65e)$ gives $L\ge149$ because both parentheses are positive integers. **Every nonzero nonnegative cycle of least period below 149 therefore occurs in the table.** This restriction does not apply to negative cycles. For example, ABN Table 1 includes negative cycles of periods 84 and 103.

### Counting the reduced orbits

[Claude's count](../claude/review/checks/count_reduced_orbits.py) groups returns by the least cyclic rotation of the branch word and counts subsets of the available values that witness every A. The [independent integer check](../experiments/LatticeCycleCounts.py) iterates every nonempty subset of each leaf directly, keeping those that realize its word, and deduplicates by the least sorted tuple across the lap. Every candidate is represented at some leaf. Every counted subset is checked to be a genuine orbit. The six words give the same coordinate sets in both checks. For the 46-step word the two values at the chosen rotation are 182 and 255.

An orbit with $k$ distinct nonzero entries has $\binom{n}{k}$ lifts to dimension $n$ up to permutation. Choose positive multiplicities for each of the $k$ entries and a nonnegative number of zeros, summing to $n$. The coordinate order and multiplicities never change, so the choices stay distinct even up to time rotation. For example the pair $(2,3)$ gives $(0,2,3)$, $(2,2,3)$ and $(2,3,3)$ in dimension three.

| Least period | Signed integer cycles up to coordinate permutation |
| ---: | --- |
| 2 | $n$ |
| 5 | $\binom n2$ |
| 8 | $5\binom n2+11\binom n3+6\binom n4+\binom n5$ |
| 46 | $\binom n2$ |

### Checking the signs at these four periods

This small diagnostic uses the negative product estimate of [Kucinski, Theorem 1 and Corollary 2](https://monks.scranton.edu/files/pubs/kucinski.pdf#page=3) on the largest magnitude. If any coordinate is negative, the closure equation forces $3^a>2^L$ and all coordinates are nonpositive. The maximum magnitude $y_t$ halves on E and goes to $\lfloor3y_t/2\rfloor$ on A. Put $m=\min_t y_t>0$. Then

$$
2^L=\prod_{t\text{ active}}\left(3-\frac{y_t\bmod 2}{y_t}\right)\ge (3-1/m)^a.
$$

For $L=46$ we must have $a\ge30$. If $m\ge10$, we get $2^{46}\ge(29/10)^{30}$, which fails by exact integer comparison. The same test with the least possible $a$ succeeds in bounding $m\le9$ for 2, 5 and 8 as well. At the minimum phase it suffices to check the 511 nonempty subsets of $\{-9,\ldots,-1\}$. Direct iteration under the original signed rule finds one fixed start, eleven with first return at 3 and 499 without a return through 46. None has any of the four least periods. Thus the same four counts hold over all signed tuples. [Claude's independent direct calculation](../claude/review/checks/short_cycles_direct.py) already covers both signs at 2, 5 and 8.

Run the following from the repository root. The first command checks just the signs. The second also rebuilds the entire repeat table and checks all 596 trees against the earlier counts.

~~~sh
python3 -B experiments/LatticeCycleCounts.py --negative-only
python3 -B experiments/LatticeCycleCounts.py --jobs 8
~~~

[Kucinski, Tables 1–2](https://monks.scranton.edu/files/pubs/kucinski.pdf#page=4) already covers the plane through period 400. This establishes a baseline for the short periods in dimension two. That finite horizon alone does not exclude longer orbits at a specified frequency. The counting argument here covers arbitrary finite dimensions for the four indicated lengths. It does not settle all lengths in ABN Table 1.

### How Lean verifies the classification and counts

[The three public theorems](../lean/LatticeClassification.lean) use the same signed integer map as the original exclusion. The [definition of least period](../lean/LatticePeriodBase.lean) requires a positive return and rules out every earlier positive return. In particular the fixed point $(-1)$ returns at tick 46 and has least period 1.

* `period_classification` gives exactly the four possible pairs of least period and all-even count in the stated region. It covers nonzero cycles with fraction at least $24/65$ regardless of period, and nonzero nonnegative cycles with period below 149 regardless of fraction.
* `period_gap` excludes every least period from 47 to 148 inclusive for nonnegative tuples in every finite dimension. It has no such conclusion for negative entries.
* `signed_counts` proves all four formulas above for arbitrary finite dimensions on **signed** tuples.

**Why another computation?** A short return sufficed for the exclusion. To prove completeness of the list, the [stronger search](../lean/LatticeCatalog.lean) checks all subsets of the surviving rows at a proposed stop. Each nonzero subset still witnessing all previous A ticks must reach a listed support in at most 45 more ticks. The checker can continue if the proposed stop fails. The limit of seven rows at a stop is a shortcut for evaluation. Exceeding that size never certifies a branch. [The proof](../lean/LatticeReach.lean) selects exactly the rows used by a real orbit, so every such orbit must visit a listed support. The 26 listed supports are candidate data in Lean. Completeness is checked by the sweep and their periods and distinctness are checked independently [in the kernel](../lean/LatticeCanonical.lean).

**What is counted?** The [Counts predicate](../lean/LatticeCounts.lean) requires a list of the stated length. Every entry has the requested least period. For each actual tuple of that period, **exactly one** pair of a time in its first lap and an index in the list matches it up to permutation. This simultaneously rules out omissions, double counting and extra representatives. [The multiplicity proof](../lean/LatticeMultiplicity.lean) constructs this list by assigning positive multiplicities and zero padding. It defines binomial coefficients by Pascal's recurrence. For example, the period-eight count in dimension three is $5\binom32+11\binom33=26$.

**Trust boundary.** [The native computation](../lean/LatticeCatalogEval.lean) proves `classSweep = true`. The axiom audit of the three public theorems adds only `Lattice2465.classExhaustive._native.native_decide.ax_1_1` to the standard three axioms. It does not depend on the original exclusion's native evaluation. [The negative bound](../lean/LatticeNegative.lean), [the 512-subset check](../lean/LatticeSigned.lean) including the empty support, the implication from a successful sweep to the formulas, and the multiplicity argument all use only the standard axioms. The Python counts and CSV are never imported by Lean.

To rebuild just this part and check example counts in dimensions 2, 3, 5 and 10, run

~~~sh
python3 -B paper/check-lattice-2465.py --only classification --jobs 8
~~~

## Four additional periods checked independently

**Status.** Lean proves all four formulas in [`additional_signed_counts`](../lean/LatticeExtraCounts.lean) with the same `Counts` definition as above. The fixed-point proof is independent of the searches. For periods 3, 11 and 19 the [nonnegative classification](../lean/LatticePeriods.lean) excludes every nonzero nonnegative orbit.

| Least period $q$ | Minimum active count for a negative entry | Bound on $m$ | Signed cycles in dimension $n$ up to permutation |
| ---: | ---: | ---: | --- |
| 1 | 1 | 1 | $n+1$ |
| 3 | 2 | 5 | $n+3\binom n2+\binom n3$ |
| 11 | 7 | 35 | $n+\binom n2$ |
| 19 | 12 | 295 | $15\binom n2+13\binom n3+4\binom n4+\binom n5$ |

At a fixed point the all-even rule forces every coordinate to be zero. The active rule gives $x=-(x\bmod 2)$ in each coordinate. Thus every tuple over $\{0,-1\}$ works, and its class is determined by the number of entries equal to $-1$.

For the other three periods, [Claude's forward search](../claude/review/checks/negative_short_lengths.py) tracks which initial magnitudes can return and which subsets supply all required odd entries. The [independent check](../experiments/LatticeShortCounts.py) works backwards. For every active count $a$ with $3^a>2^q$, take the largest integer $M$ satisfying $(3M-1)^a\le 2^q M^a$. The [product bound](#checking-the-signs-at-these-four-periods) places every magnitude at a common phase in $[0,M]$. The table uses the least feasible $a$, which gives the largest bound.

For each possible ordering of the $a$ active and $q-a$ all-even ticks, start at each magnitude from 1 through $M$ and undo the ticks in reverse order. An all-even tick doubles the magnitude under reversal. An active tick sends $2j$ to $3j$ and $2j+1$ to $3j+1$ in forward time. Thus a value congruent to 2 modulo 3 has no predecessor, and otherwise the predecessor of $y$ is $\lfloor(2y+1)/3\rfloor$.

Every possible nonzero coordinate at the chosen phase must return to itself in this test. Replay every nonempty subset of the returning values with negative signs under the original map. Require the exact branch choices and first return at $q$. Since both branches preserve order, the least tuple across the lap with coordinates in descending order identifies the orbit up to time shift and permutation. For example, period 19 gives 15 pairs, 13 triples, four quadruples and one quintuple. In dimension three the pairs contribute $15\binom32=45$ cycles and the triples contribute 13, giving 58.

In dimension two the four formulas give 3, 5, 3 and 15, as in [ABN, Table 1, p. 4](https://www.researchgate.net/profile/Zachary-Bradshaw-2/publication/391700765_On_a_Lattice_Collatz_Function_with_Nontrivial_Cycles/links/6823571d8a76251f22e16363/On-a-Lattice-Collatz-Function-with-Nontrivial-Cycles.pdf#page=4). Counting the two coordinate positions separately gives 4, 9, 5 and 30, agreeing with [Kucinski, Table 1, p. 4](https://monks.scranton.edu/files/pubs/kucinski.pdf#page=4). A singleton support has three labelled lifts in the plane, a pair has two, and the zero tuple is counted once at period 1.

**How Lean checks completeness.** The [negative search](../lean/LatticeNegativeSearch.lean) starts one row for each possible nonzero coordinate. It tracks the starting and current values. It can take an active step whenever at least one row is odd. An all-even step removes the odd rows. An actual tuple always keeps a row for each nonzero coordinate under its own decisions, including the odd coordinate needed at each active step. After one lap every row used by that tuple has returned to its initial value. The checker now takes subsets of just the returning rows, avoiding an initial enumeration of $2^{295}$ sets. It tests each subset under its own signed dynamics. A subset that is fixed or fails to return at the requested time cannot have the requested least period. Every other subset must visit a catalog entry. The [catalog checks](../lean/LatticeExtraCatalog.lean) verify actual least periods and separate representatives in the kernel. The [general counting theorem](../lean/LatticeCounts.lean) then handles multiplicities and zeros.

**Axiom audit.** [The fixed-point proof](../lean/LatticeMoreCounts.lean) uses only standard axioms. The negative searches at 3 and 11 also reduce in the kernel. Their final counts use the earlier native nonnegative catalog check. Period 19 needs both that evaluation and `Lattice2465.extraNineteen._native.native_decide.ax_1_1` for its negative search. Neither Python implementation supplies any proof input. The clean classification build above runs both evaluations, audits the dependencies and replays the declarations.

Only periods **84 and 103** remain among the ten in [ABN, Open Problem 2][ABN]. The corresponding [Lean-checked bounds](../lean/LatticeClassChecks.lean) on $m$ are 8,460 and 1,385 at minimum active counts 53 and 65. The independent check computes only these bounds for the two longer periods.

~~~sh
python3 -B claude/review/checks/negative_short_lengths.py | grep '^length'
python3 -B experiments/LatticeShortCounts.py
~~~

## What remains at periods 84 and 103

**Status.** The argument here combines the Lean nonnegative gap, a written reduction and small exact Python checks. The two all-dimension counts are still open in this project. Our cost sample does not certify either search.

### Only one active count survives at each length

Let $q$ be the least period, $a$ the total number of active ticks and $b_t$ the number before tick $t$. By the [nonnegative gap](../lean/LatticeClassification.lean), there must be a negative coordinate. The closure equation then gives $D=3^a-2^q>0$ and all coordinates are nonpositive. Write $y$ for the magnitude of any coordinate. On A the new magnitude is $\lfloor 3y/2\rfloor$. On E it is $y/2$.

Start at a minimum of $qb_t-at$ on the lap. Its net change is zero, so every prefix of the rotated word has $qb_t\ge at$. The active positions $p_i$, indexed from zero, satisfy $p_i\le\lfloor qi/a\rfloor$. With $\epsilon_i$ the parity of this coordinate just before active step $i$, expanding the recurrence gives

$$
D y_0 = \sum_{i=0}^{a-1}\epsilon_i 2^{p_i}3^{a-1-i}
\ \le\ \sum_{i=0}^{a-1}2^{\lfloor qi/a\rfloor}3^{a-1-i}.
$$

The phase depends only on the common word. This bounds **all coordinates simultaneously**, so it suffices to test subsets of the integers from 1 through the floor of the right side divided by $D$. This is the [earlier rotation argument](lattice-coordinate-covers.md#3-a-rotation-with-all-coordinates-at-most-867) applied to magnitudes. [Fernández and Ibáñez, Theorem 8.2, Eq. (18)](https://arxiv.org/pdf/2607.24844#page=14) treat the scalar positive case with the opposite sign of the denominator. We use their positional bound and expand the signed recurrence directly.

| $q$ | Smallest feasible $a$ | Bound at that $a$ | Maximum bound over all larger $a\le q$ | Nonempty sets checked for the larger counts |
| ---: | ---: | ---: | ---: | ---: |
| 84 | 53 | 6,143 | 12 | 4,095 |
| 103 | 65 | 1,004 | 14 | 16,383 |

The [small-box check](../experiments/LatticeLongBounds.py) evaluates the integer bound separately at every feasible $a$. It iterates each set from the last column under the signed rule, stopping at a first return or at $q$. None first returns at $q$. Thus the only remaining possibilities are **53 A and 31 E** at period 84 and **65 A and 38 E** at period 103. Both pairs are coprime. By the [cycle lemma, Armstrong, Rhoades and Williams, Theorem 3.1](https://arxiv.org/pdf/1305.7286#page=6), rotation alone still leaves $\binom qa/q$ words, over $10^{21}$ and $10^{26}$ respectively.

### No additional distinct nonzero value fits the six known words

Fix one of the six planar words in [ABN, Table 1, p. 4](https://www.researchgate.net/profile/Zachary-Bradshaw-2/publication/391700765_On_a_Lattice_Collatz_Function_with_Nontrivial_Cycles/links/6823571d8a76251f22e16363/On-a-Lattice-Collatz-Function-with-Nontrivial-Cycles.pdf#page=4). Use the actual positions $p_i$ at the published phase in the numerator, with all $\epsilon_i$ set to 1 for an upper bound. This needs no special rotation. The [fixed-word check](../experiments/LatticeLongPilot.py) reverses the word for every magnitude in that range.

| Period | Magnitudes at the published phase | Upper bound | All returning nonzero magnitudes |
| ---: | --- | ---: | --- |
| 84 | 527, 461 | 704 | 461, 527 |
| 84 | 1511, 1134 | 2098 | 1134, 1511 |
| 84 | 1117, 903 | 1621 | 903, 1117 |
| 84 | 1033, 1012 | 1453 | 1012, 1033 |
| 84 | 934, 907 | 1411 | 907, 934 |
| 103 | 249, 199 | 366 | 199, 249 |

The check verifies the least periods, distinctness up to cyclic rotation, and an active tick witnessed by each coordinate alone. Consequently, each of the six words requires both values and allows only repetitions and zeros in addition. These words contribute exactly $5\binom n2$ and $\binom n2$ classes respectively. Those are **lower bounds** for the two full counts. Any additional class must use a different cyclic word.

### A different phase for searching the remaining words

Let $x_t$ be the largest magnitude. Both branches preserve order. Start at a maximum over the lap of

$$
H_t=x_t^a 2^{at-qb_t}.
$$

This quantity is periodic and constant across an E step. Start specifically at the active end of a maximizing plateau. At that first A step an even $x_0$ would multiply $H$ by $3^a/2^q>1$. Thus $x_0$ is odd and satisfies $(3x_0-1)^a\le 2^q x_0^a$. It is at most 8,459 or 1,385. **This phase can differ from the numerator phase.** For example, the second planar pair starts here at magnitudes 6,371 and 4,779. Applying the earlier 6,143 cutoff here would lose the cycle.

The [pilot](../experiments/LatticeLongPilot.py) combines the possible maxima in a single tree, extending Claude’s [negative pilot](../claude/review/checks/negative_pilot.py). Each row tracks an initial magnitude, its current value, the active ticks it has witnessed and whether it can still be the maximum.

1. Remove odd rows on E. At A, remove any odd row with $D y_t<3^{a-1}$. To see why, expand closure from that very tick. Its first term alone is $3^{a-1}$.
2. A row remains eligible to be the maximum only if it has satisfied $y_t^a 2^{at}\le y_0^a 2^{qb_t}$ at every prefix. Remove rows larger than the largest eligible maximum. A genuine maximum remains eligible, so this cannot remove a coordinate of a real solution at the chosen phase.
3. Reject a prefix if no eligible maximum remains or if an earlier A has lost its last odd witness. Stop sampling when at most six rows remain. A full search would directly replay at most 63 nonempty subsets at such a stop, checking the prefix, least period and word of each. The pilot does not perform this last search.

Every planar example retained both coordinates throughout. The numbers of rows first fell to six or fewer after 41, 34, 25, 28, 29 and 24 ticks in table order. To gauge the cost away from the controls, we sampled 32 paths per length with seed 2465, choosing uniformly among surviving children. At each depth, weight the visited node by the product of the preceding branching degrees, then sum over the path. Each node is reached with probability equal to the reciprocal of its weight. This is [Knuth’s backtracking estimator](https://cs.stanford.edu/~knuth/persi75-talk.pdf#page=5).

| Period | Smallest estimate | Median | Mean | Largest estimate |
| ---: | ---: | ---: | ---: | ---: |
| 84 | 1,536 | 2,383,872 | 85,843,504 | 2,046,820,352 |
| 103 | 768 | 33,280 | 454,312 | 6,422,528 |

These estimate nodes in the truncated tree only. They omit the cost of replaying subsets and the variation in work per node. The spread is too large for a runtime prediction. Period 103 is the better candidate for a capped exact search. Pending independent review, no full search was run.

~~~sh
python3 -B experiments/LatticeLongBounds.py
python3 -B experiments/LatticeLongPilot.py
~~~

## Scope and precedents

[ABN, Proposition 8, pp. 9–10](https://www.researchgate.net/publication/391700765_On_a_Lattice_Collatz_Function_with_Nontrivial_Cycles) states the planar exclusion. Its final computational step mentions length 65. The ratio permits every multiple of 65. Our [earlier planar check](lattice-collatz-review.md#exact-planar-enumeration) treated all periods in dimensions one and two.

[Kucinski, Theorem 1 and Corollary 2, pp. 6–9](https://monks.scranton.edu/files/pubs/kucinski.pdf#page=9) bounds the active fraction using coordinate extrema for the Gaussian map. Applying the same product estimate to the maximum already gives a small phase. Minimizing $H$ also constrains every continuation. The [earlier coordinate reductions](lattice-coordinate-covers.md) are unnecessary for the exhaustive check.

[Carelli, §3, Proposition 10 and Theorem 14](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.175/LIPIcs.ICALP.2026.175.html) treats cycles with a supplied length bound for single linear-constraint loops and existence of some short cycle in the one-variable case. Here both dimension and period are unrestricted and the frequency is prescribed. We make no priority claim. The result is specific to the stated tuple rule and fraction. Ordinary Collatz convergence remains open.

[ABN]: https://www.researchgate.net/profile/Zachary-Bradshaw-2/publication/391700765_On_a_Lattice_Collatz_Function_with_Nontrivial_Cycles/links/6823571d8a76251f22e16363/On-a-Lattice-Collatz-Function-with-Nontrivial-Cycles.pdf#page=14
