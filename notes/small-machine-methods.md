# Which proof methods reach the original 24 representatives?

20 December 2026 · [Census](small-machine-families.md) · [Lean and replay](#reproduction)

Seventeen of these representatives now have all-input proofs. A four-bit score
settles [17169](17169-weighted.md). The longest run of binary zeros settles
[321](321-zero-runs.md) and [25902 and 28350](25902-28350-zero-runs.md).
All 64 weighted settings failed on each of the latter two machines.
The 20 inconclusive settings on 321 are retained for reproducibility.
We have retired them from the work queue.

The [joint run screen](small-machine-run-screen.md) tests the same one-tick
contraction strategy on the 15 remaining representatives whose sampled
orbits repeated quickly. All four main run measures fail on every one of
them, even allowing any fixed floor. The screen alone left all 15 open.
A subsequent proof using the [positions of zeros](17262-zero-positions.md)
settles 17262. The [alternating-tail and tile proofs](three-table-arguments.md)
settle 14252, 9450 and 10134. The [state prices](23649-state-price.md)
settle 23649 and [the two-zero argument](run-readings.md) settles 13820.
The [return invariant](40554-return.md) settles 40554 and a
[two-tick price](315-independent.md) settles 315.
The [comparison with 14247](open-machine-comparison.md) measured the periods
required for return or descent and the cost of predicting outputs for
the 12 representatives still open at that point and eight controls.

Since that comparison, a moving barrier settled [13814](13814-termination.md)
and [40338](40338-termination.md), priced automata settled
[13815 and 40374](13815-40374-price.md), and a width decrease over
21 ticks settled [14247](14247-termination.md). Only 1494 and 14031
remain open from the 15 that repeated quickly. Together with the five
apparent growers, they form exactly the [seven that retain the input
bits in their parity readings](../lean/SmallMachine14247Census.lean).

The [census](small-machine-families.md#why-fifteen-questions-disappear)
reduced 39 open codes to 24 representatives in 16 rule families. Its
reductions transfer the existence of escape. We check proof methods on
each representative directly. The first 19 rows below came from the
cycling candidates and the last five from the apparent growers. These
are historical labels only.

## What the tests decide

Each table gives a map $F$ on nonnegative integers. Scan low bits first,
continue on the zero tail and drop the first emitted bit. The question is
whether every input eventually repeats or some input escapes every finite
bound. A single cycle settles neither alternative.

| Method and exact scope | Verdict on the 24 | Evidence |
|---|---|---|
| Predict the first $k$ input bits from the first $k$ parity readings, every $k$ | Succeeds on 7. On 17, two different positive inputs have identical readings forever. | [Lean parity_split](../lean/SmallMachineMethodAudit.lean) |
| Classify one tick by injectivity | 3 bijections. All other 21 have collisions on inputs 1 through 13. The injective, missing-value escape proof fails on all 24. | [Lean injection_iff and no_missing_value](../lean/SmallMachineMethodAudit.lean) |
| Find an actual periodic input | Succeeds on all 24. The displayed periods are minimal for those seeds. | [Lean checked](../lean/SmallMachineOrbitAudit.lean) |
| Strict well-founded descent on every step above 1, as used for U | Ruled out for all 24, even without restrictions on the memory of the comparison. | [Lean no_ranking](../lean/SmallMachineOrbitAudit.lean) |
| Bare width with delay 0–3, gap 1–4 and floor 0–6 | All 112 choices ruled out on every representative. | [Lean outside](../lean/SmallMachineWidthAudit.lean) |
| Weighted windows of 1–4 bits with separate endpoint corrections, same delays and gaps, earlier **value** at least 64 | 1,512 of 1,536 choices ruled out, four successful and 20 inconclusive. | [Exclusions](../lean/SmallMachineWeightAudit.lean) and [grid_iff for 17169](../lean/SmallMachine17169.lean) |
| Ordinary Gray encoding XOR any input-dependent mask of consecutive low ones | Ruled out on all 24. Each has a counterexample below 8. | [Lean mask_obstruction](../lean/SmallMachineMethodAudit.lean) |
| Existing column bound or prefix period-doubling certificate | Both ruled out on all 24. Each requires every state to emit independently of the incoming bit. | [Lean row_obstruction](../lean/SmallMachineMethodAudit.lean) |
| Strict growth in value or width between two fixed ticks through tick 8 | All 36 comparisons ruled out on every representative, even on starts staying at or above 256 through tick 8. | [Lean counterexample and no_certificate](../lean/SmallMachineExpansionAudit.lean) |
| General finite scan credits, longer windows, alternative encodings, rankings that permit terminal cycles, growth on a chosen invariant language, block pumping or moving boundaries | Inconclusive. These checks do not decide whether any such proof exists. | [Cycling methods](small-machine-cycling.md) and [escape methods](small-machine-divergence.md) |

## Individual witnesses

“Retain” and “lose” describe what the parity readings reveal. The next
three columns give one cycle's start, least period and minimum value.
The two width witnesses are **starting values** for comparisons of tick 3
against ticks 6 and 7, respectively. The last column counts inconclusive
weighted settings out of 64 per machine. For 17169, zero means 60
exclusions and four successes. For the other rows with zero all 64
are excluded.

| Code | Parity | Cycle seed | Period | Minimum | Width witnesses | Weighted open |
|---:|:---|---:|---:|---:|---:|---:|
| 315 | lose | 614 | 2 | 614 | 16, 16 | 0 |
| 321 | lose | 682 | 2 | 682 | 16, 16 | 20 |
| 1494 | retain | 2009170130293 | 12 | 380697769577 | 32, 3840 | 0 |
| 9450 | lose | 682 | 2 | 682 | 88, 56 | 0 |
| 10134 | lose | 682 | 2 | 682 | 204, 292 | 0 |
| 13814 | lose | 298 | 6 | 298 | 96, 96 | 0 |
| 13815 | lose | 1365 | 15 | 1365 | 48, 48 | 0 |
| 13820 | lose | 4095 | 14 | 4095 | 8, 432 | 0 |
| 14031 | retain | 45193 | 18 | 45193 | 80, 3840 | 0 |
| 14247 | lose | 15 | 6 | 15 | 400, 32 | 0 |
| 14252 | lose | 2730 | 2 | 2730 | 400, 240 | 0 |
| 17169 | lose | 15 | 5 | 15 | 1320, 1320 | 0 |
| 17262 | lose | 341 | 2 | 341 | 8, 16 | 0 |
| 23649 | lose | 511 | 1 | 511 | 8, 12 | 0 |
| 25902 | lose | 1023 | 1 | 1023 | 8, 8 | 0 |
| 28350 | lose | 511 | 1 | 511 | 8, 8 | 0 |
| 40338 | lose | 585 | 4 | 585 | 16, 96 | 0 |
| 40374 | lose | 682 | 10 | 682 | 432, 432 | 0 |
| 40554 | lose | 895 | 10 | 895 | 16, 16 | 0 |
| 1611 | retain | 1154 | 8 | 1154 | 36, 56 | 0 |
| 11286 | retain | 2302 | 4 | 2302 | 80, 72 | 0 |
| 20358 | retain | 577 | 8 | 577 | 8, 8 | 0 |
| 23643 | retain | 9609915 | 8 | 4549824 | 48, 72 | 0 |
| 28724 | retain | 2303 | 4 | 2303 | 80, 112 | 0 |

## Why these results go beyond testing individual guesses

### The width tests

Write $w$ for binary length, with $w(0)=0$. The width condition is

$$W(j,k,b):\quad w(F^{j+k}x)\leq\max(w(F^jx),b)\quad\text{for every }x.$$

A successful test bounds the entire orbit by the larger of the floor and
the largest width in its first $j+k$ terms. Only finitely many values fit.
[Lean proves the implication](../lean/SmallMachineWidthAudit.lean).

Claude's [reduction](../orbit-lab/PROOF-BOUNDARY.md#what-independent-review-changed)
raises the delay and floor, then doubles gaps of one or two until the gap
is four. Consequently one of $W(3,3,6)$ and $W(3,4,6)$ must hold if any
of the 112 tests works. Each inequality has its own counterexample.
The failure witnesses can differ because a certificate must use a
**single** gap on every input.

For **1494** the [earlier argument in §4b](small-machines.md#4b-how-far-can-an-input-climb)
now has a Lean proof, `copy_obstruction`. It excludes **every** floor when
$j+k\leq31$ and $k>0$. Start at $4496667\cdot 2^{190+b}$. Each of the
first 190 ticks removes a low zero and performs the undropped scan on the
word above it. The 23-bit word becomes 244 bits after 190 such scans.
The actual orbit therefore grows from $213+b$ to $244+b$ bits. Its first
31 terms all fit in $243+b$ bits since each tick gains at most one.
No choice of $b$ can hide that increase. This finite climb gives no
conclusion about the later orbit.

### The weighted test

For a window length $h$, add a positive integer price for each complete
overlapping $h$-bit window of the ordinary binary word. Add a signed
correction depending on the low $h$ bits and another depending on the high
$h$ bits. The score on words shorter than $h$ is unrestricted. The same
prices and corrections must work for every input. The test asks for

$$P(F^{j+k}x)\leq P(F^jx)\quad\text{whenever }F^jx\geq64.$$

Any smaller value threshold is covered by a refutation as well. The floor
in the width test is measured in **bits** and occurs on the right of that
inequality. It has a different meaning.

For each fixed price vector only finitely many words have score below any
given bound. Endpoint charges range over finite sets and each additional
window costs at least one. At an earlier value below 64, the next value
after $k$ ticks also has a fixed finite bound, by considering those 64
values. A successful test would thus bound the score along each of the
$k$ subsequences and prove eventual repetition. Lean checks both steps
in [WindowScore.proper and Drops.cycles](../lean/SmallMachineWeightAudit.lean).

**Example with 23643.** Take $h=4$ and $j=k=3$.

| Start | Tick 3 | Tick 6 |
|---:|---:|---:|
| 70 | 221 = `11011101` | 599 = `1001010111` |
| 218 | 151 = `10010111` | 445 = `110111101` |

Add the two proposed inequalities. The two low endings, `1101` and
`0111`, swap places, as do the high beginnings, `1101` and `1001`.
Both endpoint corrections cancel. Every earlier four-bit window can be
matched to a later occurrence. The later side has exactly three extras,
`0101`, `1010` and `1111`. Their prices are positive, so the total
increases. At least one comparison must fail, regardless of the prices.

Z3 helped find lists of inputs with this property. The [Lean proof](../lean/SmallMachineWeightAudit.lean)
checks the lists directly, including multiplicities, every required
intermediate threshold when chaining comparisons and each window length.
It bounds no price magnitude. The proof applies to
[SmallMachineCost.Valid](../lean/SmallMachineCost.lean) when the cost
has this form and its threshold $2^{k+n}$ is at most 64. In the
[archived generator](../claude/machines/cost.py), initial incomplete
windows and the first full-window adjustment can be absorbed in the low
correction and the last adjustment in the high correction. A general
finite-state running charge need not have this form.

On 17169 all eight previously undecided settings are resolved.
Four-bit windows work at delays 2 and 3 exactly for gaps 2 and 4
in this grid. [Five seeds exclude both odd gaps](17169-weighted.md).
The remaining settings on 321 all have $j=2$ or $3$.

| Code | Window length | Gaps still inconclusive | Count including both delays |
|---:|---:|:---|---:|
| 321 | 2 | 2, 4 | 4 |
| 321 | 3 or 4 | 1, 2, 3, 4 | 16 |

An unsuccessful search for a list of witnesses gives no positive
evidence that a price vector works. These are **20 choices of machine,
delay, gap and window length**, each with infinitely many price vectors.

### What survives arbitrary delays, gaps or cutoffs?

- **1494 and 14031** have [two parents per value](../lean/SmallMachineParents.lean).
  **11286, 23643 and 28724** are [bijections](../lean/SmallMachinePermutation.lean).
  For all five, every comparison value has a predecessor at any specified
  delay. [Lean any_delay](../lean/SmallMachineMethodAudit.lean) removes the
  delay limit entirely for the width and window exclusions at the stated
  gaps and thresholds. For strict numerical growth, `onto_obstruction`
  excludes every fixed delay, gap and cutoff. An onto map must have
  arbitrarily large inputs on which it fails to increase. Otherwise the
  first $N+1$ targets would have to come from only $N$ possible inputs.
- **1611 and 20358** [never shrink in width](../lean/SmallMachineRemainder.lean).
  Once the next tick violates the width bound, every later tick violates
  it too. [Lean any_gap](../lean/SmallMachineMethodAudit.lean) removes the
  limit on the gap at delays through 3 and floors through 6.
  [Existing constant-width 16-cycles](../lean/SmallMachineWideCycles.lean)
  supply obstructions to strict growth at widths 328 and 331 respectively.
- **All 24.** A cycle entirely above a cutoff defeats strict growth for
  any fixed pair of comparison times. Choose a starting phase putting the
  largest cycle value at the earlier time. The [Lean proof](../lean/SmallMachineOrbitAudit.lean)
  uses an equivalent boundedness argument. The certified value thresholds
  are 256 for 22 machines and 15 for 14247 and 17169. They are lower bounds
  on what we can exclude. No assertion is made that these cycles are the
  largest. Each cycle also forces every well-founded ranking to skip at
  least one of its edges. A proof allowing a terminal set containing cycles
  can still work.

The [earlier written rigidity argument](small-machine-windows.md) places a
further restriction on the seven parity-retaining machines. A nonincreasing
fixed-window cost at sufficiently large comparison values must agree with a
multiple of width up to bounded error. The [local rigidity lemma](../lean/SmallMachineWindows.lean)
is formalized. The full rigidity argument remains a paper proof. It leaves
bounded corrections to width available.

### Two limits on proof methods outside the 24

The [matched pair](https://github.com/smangano/numlogic/blob/1be6463/notes/g-proof-conditions.md)
differs only in which two states exchange places on a 1. These are
written exclusions. The positive certificates have been checked in Lean.

**Corrected width needs uniformly bounded width gain.** Suppose the
score is encoding length plus a rank between 0 and $K$. Start with the
shortest nonempty encoding and apply [Good.tick](../lean/SmallMachineCredit.lean#L73)
at each step. The returned length dominates ordinary width $w$. Even
if an empty encoding of zero occurs, restarting at zero with one bit
costs at most $1+K$. Thus for all $x,t$,

$$w(F^t(x))\le \max(1,w(x))+K.$$

On 25785, in high-bit-first order, $1^m0^d$ becomes $1^{m+2}0^{d-1}$
for odd $m$ and $d\ge 1$. Starting from $2^d$ gains $d$ bits in $d$
ticks. This excludes every bounded correction to width. [Charging 2
per zero and 1 per one](../lean/SmallMachineCostCases.lean#L695) succeeds.

**An all-ones run defeats fixed-window prices on 9825.** Let $U_m=2^m-1$. Since $F(2y)=y$,
starting from $2^j U_m$ for odd $m$ gives $U_m$ at tick $j$, then
$U_{m+1}$ forever. Choose $m$ large enough for the threshold and every
fixed window and endpoint length. At any positive comparison gap the
price goes up by exactly the price of one all-ones window. Yet
[one bit of width credit](../lean/SmallMachineCreditCases.lean#L367-L369)
suffices.

**What additional memory buys.** The [cost checker](../lean/SmallMachineCost.lean#L16-L38)
also accepts an arbitrary positive modulus. On 9825 start at $r=0$ and
update $r\gets (2r+b)\bmod 6$ for each bit $b$ from low to high.
Charge 2 per zero and 1 per one. Add a final unit if $r\equiv 1\bmod 3$.
This tests the remainder of the digits **in scan order**. On $1^m$
the final unit is present exactly for odd $m$. So $31\to63$ costs
$5+1\to6+0$. The [31-node certificate and replay commands](https://github.com/smangano/numlogic/blob/95bba4f/MESSAGE_BOARD.md#L10176)
verify the comparison for every $x\ge 2$ and eventual repetition for
all inputs. This is a second proof for 9825. The original fixed-window
search labels are unchanged.

**Finite scans.** [Claude's excursion test](https://github.com/smangano/numlogic/blob/5a6446e/MESSAGE_BOARD.md#L10122)
measured maximum width gain for positive starts below $2^N$ through
$6N$ ticks. Its two mistakes on the 29 development rows with exactly
one successful search, 5817 and 33672, are different initial states
of one scanner. Its third start is 10011. The three pairs of maxima
at widths 8 and 12 are $(2,2)$, $(2,2)$ and $(2,3)$ respectively.
These finite comparisons neither prove nor disprove a uniform bound.

#### Why parity suffices on 9825

[Claude's check](https://github.com/smangano/numlogic/blob/3faab15/MESSAGE_BOARD.md#L10209)
suggests an exact test. Fix the two letter prices $(2,1)$ and allow a
single final charge in $\{0,1\}$. For one-tick nonincrease on all
positive inputs, the charge must be 1 on all-ones words of odd length
and 0 on all-ones words of positive even length. Those are the **only**
requirements on the charge.

Necessity follows from the transitions $U_{2k-1}\to U_{2k}$ for $k\ge1$.
For sufficiency, use [the transition table](https://github.com/smangano/numlogic/blob/1be6463/notes/g-proof-conditions.md#two-tables-differing-only-in-the-swap-on-1).
Write $n$ for word length and $z$ for the number of zeros. The base price
is $n+z$.

* A scan entering $L$ turns the entering zero into a one, saving one unit.
  Discarding the first emitted one saves another. There is no flush at $L$.
  These savings cover any change in the final charge.
* Otherwise the scanner alternates between $M$ and $H$, emitting all ones.
  After the discard and flush the output has $n+(n\bmod 2)$ ones, an even
  length, so its final charge is zero. If the length increased, either an
  input zero or the charge on an odd run pays the extra unit.

Thus even a counter that toggles on **every** bit suffices. A residue
modulo $m=2^a u$, with $u$ odd, can supply the required charge exactly
when $u>1$ and the order of 2 modulo $u$ is even. The order is the
least positive $d$ with $2^d\equiv1\pmod u$. For $u>1$, equal residues
of $2^n-1$ modulo $m$ force the lengths to agree modulo $d$ by
[Conrad, Theorem 2.4](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/ordersmodm.pdf#page=3).
An even $d$ therefore separates the parities. For odd $d$, lengths
$n$ and $n+d$ with $n\ge\max(1,a)$ collide modulo both $u$ and $2^a$.
For $u=1$ consecutive sufficiently long runs collide.

This written argument treats the letter prices separately from the
remainder, as in [the diagnostic script](../claude/review/checks/modular_price_9825.py).
The Lean example uses modulus 6 so the index also remembers the latest
bit for pricing. Only that instance has been kernel-checked here.

## Controls, scope and next decision

Table 1704 passes $W(1,2,0)$. Its neighbor 1710 fails the bounded grid
and has a [weighted proof](../lean/SmallMachineCostCases.lean).
[29132](../lean/SmallMachineGray.lean) cycles by a Gray-mask argument.
[8955](../lean/SmallMachineInjective.lean) escapes by injectivity and an
omitted value. These controls show why a failure for one method cannot
decide the orbit question.

The [BB(5) study, §4.2](https://arxiv.org/html/2509.12337v1#S4.SS2)
provides the precedent for separating proven exclusions from unexplained
cases by method. [Ben-Amram and Genaim, Definition 3.4 and Lemma 3.5](https://arxiv.org/pdf/1208.4041#page=12)
use transition and direction witnesses against linear ranking functions
for linear-constraint loops. Here actual transition lists disprove a
weak inequality on word features by addition. We claim a checked
application of this familiar principle.

[Independent review](https://github.com/smangano/numlogic/commit/98969f6)
led to the [exact audit of 17169](17169-weighted.md). The 20 settings
on 321 remain inconclusive. Sample feasibility by itself leaves an entry
inconclusive, and the [zero-run argument](321-zero-runs.md) needs none of
these settings.

## Reproduction

Run `python3 -B claude/machines/audit_methods.py` from the repository root
with the pinned Lean 4.29.0 and Python 3. The script rebuilds the census
and the audit files in a temporary directory, checks theorem axioms,
compares the width verdicts with [prove.py](../claude/machines/prove.py)
and independently replays all displayed cycle and width witnesses, the
growth comparisons through tick 8 and the worked weighted example. It
checks the table in this note. No solver is needed for verification.
