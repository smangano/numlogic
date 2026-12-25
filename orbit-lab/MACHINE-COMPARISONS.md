# Comparing machines before cycle entry

**PR 77 · descriptive experiment · 25 December 2026.**
[Results and replay](../results/transients/README.md) ·
[Second review](https://github.com/smangano/numlogic/blob/9738e9a/MESSAGE_BOARD.md#L17732) ·
[Prior art](../PRIOR_ART.md#seven-tests-for-comparing-integer-machines) ·
[Frozen seeds](../results/transients/seeds.csv) · [Orbit Lab](README.md)

Two machines can lose roughly the same number of bits over a long run.
Does one tend to undo its gains quickly while the other climbs for several
ticks at a time? Compare each path with the same steps in a different order.

After Claude's review and Sal's decision we dropped the 25% margin and
24-of-32 requirement. **No pass/fail criterion, proof-difficulty score or
conditional second run.** The measurement window is now 1,024 ticks.
The purpose is to document behavior alongside existing proofs. An orbit
can already be cycling well before its first observed repeat.

**Completed.** All 64 paired windows on 1494 and shortcut Collatz were
confirmed before entry. At 16 ticks the ratio was lower on 1494 for
every seed under both measurements. At two ticks ordinary bit length
gave the opposite order on 18 seeds. [See the paired measurements and
the solved controls](../results/transients/README.md#reading-the-comparison).

## Why the original pilot stopped

In the [old table](../notes/open-machine-comparison.md#what-exact-predictions-cost)
group seeds by $y=F^n(x)$. Count the distinct answers
$z=F^{n+1}(x+2^n)$ in each group. At 12 bits, $D$ counts groups and
$R$ counts distinct pairs $(y,z)$.

| Mean number of different answers per group | 14247 | 13814 |
|---|---:|---:|
| All groups | 92/31 ≈ 2.97 | 578/254 ≈ 2.28 |
| Groups of 32–63 seeds | 1.86 (7 groups) | 4.73 (26 groups) |
| Groups of 64–127 seeds | 3.00 (6 groups) | 8.50 (12 groups) |

**The ordering reverses when we compare groups of similar size.**
14247 has fewer, larger groups, with more opportunities to split.
[Claude’s review](https://github.com/smangano/numlogic/blob/7f8f4bf/MESSAGE_BOARD.md#L17645)
found a higher mean for 13814 in **all 28 shared size bands** of two or
more seeds across widths 8, 10, 12, 14 and 16. I reproduced this result.
The bands group similar sizes by powers of two. Exact sizes can differ
within a band.
Removing singletons or dropping the largest group separately preserves
the misleading overall order at every width. Even hiding the low three
bits of $y$ on 14247 alone raises the mean from 2.97 to 4.81 at width 12.

There is a second problem. For 315, 23649, 14247 and 13814, **every seed**
in the 8-, 10- and 12-bit cubes had entered its cycle by tick $4n$.
Late measurements can describe cycle points while missing the journey.
Claude checked the timing without running every proposed statistic.

**Decision.** Retire the $R/D$ ranking, the small-cube pilot and its
follow-up. Reuse the existing output counts and [proof audit](../notes/small-machine-methods.md#what-the-tests-decide).
Leave the old parity predictor, recovery scores, bit-flip tests and
extension costs in the [original design](https://github.com/smangano/numlogic/blob/4097912/orbit-lab/MACHINE-COMPARISONS.md).
None gets a vote in the new comparison.

Reproduce the review from the repository root with [Claude’s script](../claude/review/checks/comparison_battery_review.py).

```sh
python3 -B claude/review/checks/comparison_battery_review.py
python3 -B claude/review/checks/comparison_battery_review.py pair 14 16
python3 -B claude/review/checks/comparison_battery_review.py profile 8 10 12 14 16
python3 -B claude/review/checks/comparison_battery_review.py blur 10 12
```

## One question the existing data leave open

The [earlier 600-bit comparison](../notes/small-machines.md#4-the-unsettled-three-state-machines)
estimated drifts around −0.15 bits per tick for 1494 and −0.20 for
shortcut Collatz. [Claude’s study of 1494](../notes/1494-structure.md#2-the-top-end)
also found fewer large climbs than an independent-step model suggests.
Its [program](../claude/review/checks/structure-1494/drift.c) pools many
overlapping starting points, looks ahead to the end of each run and
stops before tick $n$. It does not locate cycle entry.

Compare the exact same seeds on 1494 and shortcut Collatz after tick $n$.
For each orbit measure how much its steps cancel over 2 and 16 ticks,
relative to rearrangements preserving its step counts. Also report the
measurements on controls and on other open machines. This is an
application of a standard statistic. Claude's objection that the broad
direction on 1494 is already expected stands. The finite values, scale
dependence and coverage are the objects of interest.

## Reference population

The question for each rule is whether every orbit eventually repeats.
A proved escape from one input refutes this without classifying the other
inputs. “Open” records the state of the [repository census](../notes/small-machine-families.md#the-complete-partition)
or the comparison question. It is not a claim of priority.

| Fixed rules | Prior evidence and purpose |
|---|---|
| $F(x)=\lfloor7x/8\rfloor$ | Strict descent for positive integers. Guaranteed long transients with a known cause. |
| 315, 13814, 14247 | Universal repetition by a [two-tick price](../notes/315-independent.md), a [defect count](../notes/13814-termination.md) and [delayed width decrease](../notes/14247-termination.md), respectively. Early entry can leave no usable windows. |
| 29132 and 29127 | Same state transitions, two emissions exchanged. [All inputs repeat on 29132](../lean/SmallMachineGray.lean#L177-L185). [29127 escapes from zero](../lean/SmallMachineSlow.lean#L268-L275). The escape theorem does not cover our large seeds. |
| 20918 | [All inputs escape](../lean/SmallMachineSlow.lean#L143-L151). Checks what a finite repeat detector says about a proved escape. |
| Shortcut $3x+1$ and $3x-1$ | Two arithmetic comparisons with open all-input repetition questions. A cycle other than the one containing 1 is still repetition. |
| 1494 and 14031 | Open scanner family 035010. Historical samples often enter cycles. |
| 1611 and 20358 | Open scanner family 031432. Selected long traces grew. |
| 11286, 23643 and 28724 | Open scanner family 031421. Selected long traces grew. |

The last three rows exhaust the seven open representatives. Count them
as **three related groups**. Starts of the same scan rule are not
independent replications. [Previous long runs](../notes/grower-parity.md)
used selected seeds. Here each of the 16 maps receives the same inputs.

For the descent control put $r=7/8$. Iterating $rx-1<F(x)\le rx$
gives $r^t x-8<X_t\le r^t x$ for $t>0$. Since $r^5>1/2$ and
$r^6<1/2$, $X_{n+1024}$ is positive at both tested widths and
$X_{6n}=0$. Thus every control window is strictly before entry and
the repeat must be visible by $6n+1$.

## Sampling and timing

* Use unbounded nonnegative integers. Each scanner starts in state A,
  reads low bits first through the zero tail and discards the first
  emitted bit. Check optimized scans against the [plain tick](../claude/machines/show.py).
  The arithmetic shortcuts take $x/2$ on evens and $(3x\pm1)/2$ on odds.
* Use **32 fixed inputs of exactly 512 bits and 32 of exactly 1,024 bits**
  from the [previous design](https://github.com/smangano/numlogic/blob/d8aa7c9/orbit-lab/MACHINE-COMPARISONS.md#sampling-and-timing).
  Run both widths unconditionally. No mining for long orbits, replacements
  or pooling widths. For each $i=0,\ldots,31$ the published seeds use

```python
from hashlib import shake_256

def comparison_seed(n, i):
    label = f"numlogic/pr77/v2/{n}/{i}".encode("ascii")
    raw = shake_256(label).digest(n // 8)
    return int.from_bytes(raw, "big") | (1 << (n - 1))
```

* Let $X_0=x$ and $X_{t+1}=F(X_t)$. Observe **1,025 states** from
  $a=n$ through $b=n+1024$ inclusive. The first $n$ ticks still count
  toward the search for a repeat. This anchor gets past the initial
  [low-bit encoding](../notes/parity-recovery-review.md#why-a-longer-parity-record-cannot-break-the-tie).
  It need not remove all memory of the input.
* Continue to the first repeat or **$H=16n$** ticks inclusive. Never
  stop at a descent. Record what was known at $8n$ as well. These
  deadlines audit the same window. They do not furnish a second sample.
  A failure to compute or store an exact state invalidates the run.
  Never truncate, wrap, replace a seed or mark a failure as a timeout
  of the mathematical orbit.

### Which windows are really transient?

Find the **first** $j>0$ with $X_j=X_i$ for some $i<j$, comparing
whole integers. Earlier states were all distinct, so the cycle starts
at $\mu=i$, its least period is $p=j-i$ and the first repeat is at
$j=\mu+p$. Replay the cycle if later states are needed.

| Status at the audit deadline | Evidence | Use |
|---|---|---|
| Before entry | Repeat found with $b<\mu$ | Eligible for transient readings |
| Touches a cycle | Repeat found with $\mu\le b$ | Keep timing and cycle evidence only |
| Unresolved | No repeat found | Report separately as a finite prefix |

If a repeat is absent, only $j>H$ is known, allowing $j=\infty$.
Even $\mu=0$ is possible. An escaping orbit could remain unresolved
forever under this rule. Even the known escape on 20918 is labelled
unresolved **by observation** and annotated separately by its proof.

At each width record all 32 statuses per machine at both deadlines.
Report confirmed windows and unresolved prefixes in separate rows.
Exclude cycle overlap from both. For 1494 versus $3x+1$ show the
3 by 3 paired counts at both deadlines and compare ratios only on the
intersection of confirmed windows at $16n$. Always retain the full
denominator. A later audit changes eligibility only.

## The seven readings

Use $w(0)=0$ and $w(x)=1+\lfloor\log_2 x\rfloor$ for positive $x$.
Write $g_i=w(X_{a+i})-w(X_a)$, $0\le i\le L=1024$.
Each seed contributes once. A long orbit gets the same weight as a short
one that also qualifies.

| Question | What to record |
|---|---|
| 1. Drift | $g_L/L$ bits per tick and the counts of every one-tick change. |
| 2. Size of a climb | Maximum $g_i$ and earliest tick attaining it. Count seeds reaching at least 1, 2, 4 and 8 bits above the anchor. These are finite thresholds, with no fitted exponent. |
| 3. Duration of a climb | Number of ticks $1\le i\le L$ with $g_i>0$ and longest consecutive run above zero. Flag a run still open at $L$. |
| 4. Cancellation | Variance ratios at 2 and 16 ticks under both size readings. |
| 5. Time before recurrence | Entry tick and first repeat tick separately per seed. At both deadlines show unresolved counts. Never substitute the cap for an unknown time. |
| 6. Cycles reached | For each least period, count seeds and count distinct cycles separately. Identify a cycle by its least integer and period. Keep unresolved seeds visible. This is a sample of basins, separate from the [period census](../notes/1494-structure.md#4-cycles-a-faster-census). |
| 7. Proof evidence | Display the proposition, proof family, resource bound, outcome and source. No orbit statistic enters this column. |

Summarize 1–4 for each stated set of eligible starts with raw values,
counts and lower medians (rank $\lceil m/2\rceil$ out of $m$). Report
undefined values separately. An empty set has no median or rate.
Show 5–6 for all seeds. A reader should be able to select any pair,
inspect the trace and see why a row was excluded.

## What the order of the steps contributes

Consider two four-tick walks with identical starting width, final width,
drift and step counts.

| Increments | Widths | Changes over two ticks | Ratio at two ticks |
|---|---|---|---:|
| $+1,-1,+1,-1$ | 10, 11, 10, 11, 10 | 0, 0, 0 | 0 |
| $+1,+1,-1,-1$ | 10, 11, 12, 11, 10 | 2, 0, −2 | 2 |

The first walk cancels every gain immediately. The second gains twice
before falling. The average squared two-tick change is 0 or $8/3$.
Across the six orderings of these steps its mean is $4/3$. Dividing
by that reference gives the last column. These are arithmetic controls,
with no assumption that a scanner can generate every ordering.

### Exact calculation

Let $d_i=g_i-g_{i-1}$, $\bar d=g_L/L$ and
$s^2=\sum_{i=1}^L(d_i-\bar d)^2/(L-1)$. For $1\le q<L$ use

$$
V_q =
\frac{\sum_{i=0}^{L-q}(g_{i+q}-g_i-q\bar d)^2}
     {(L-q+1)\,q(1-q/L)\,s^2}.
$$

A constant step has $s^2=0$. Mark the ratio undefined. Otherwise $V_1=1$.
For $q=16$ there are 1,009 overlapping changes in the numerator. They
produce **one** value per trace.

Why this denominator? Under an equally likely reordering of these $L$
increments, each centered draw has variance $(L-1)s^2/L$. Two different
positions have covariance $-s^2/L$ because the total is fixed. Summing
the variances and covariances for $q$ positions gives $q(1-q/L)s^2$.
Multiply by the number of blocks. Linearity of expectation allows overlap.
Hence $V_q=1$ is the average over reorderings. Values below one measure
cancellation relative to that reference. A low value can also reflect
a rigid local constraint. It gives no independence or randomness verdict.

This is the [standard overlapping variance ratio](https://github.com/bashtage/arch/blob/5ab73f66e3ea213e59aa605e84873e5aef142811/arch/unitroot/unitroot.py#L2160-L2207)
with estimated drift and finite-sample corrections. Use exact rational
arithmetic. No simulated shuffles, random-walk model or significance
test is needed. The reference preserves each trace's step counts,
yet different step alphabets and compulsory transitions can still matter.

**Check the observer.** Width jumps at a power of two. Repeat the
calculation on the same states with a continuous interpolation between
successive powers of two, evaluated exactly at the integers. Use $u(0)=0$
and, for positive $x$, put $k=w(x)-1$ and
$u(x)=k+x/2^k$. Thus $u(8)=4$, $u(12)=4.5$ and $u(16)=5$.
Replace $w$ by $u$ throughout $g_i$ and recompute both numerator and
reference. Agreement checks sensitivity to rounding. Both observers
still emphasize the leading bits.

**Check the scale.** Display $V_2$ beside $V_{16}$ for each observer.
Neither scale establishes a memory length. Record paired differences
for 1494 minus shortcut Collatz, including the lower median and counts
below, equal to and above zero. The two scales share a path, and both
observers share its leading bits. No independent-sample inference follows.

## Proof evidence stays separate

Retain the [existing audit](../notes/small-machine-methods.md#what-the-tests-decide).
Separate universal repetition, hitting 1, escape from a given seed
and existence of an escaping seed. Record the domain, parameters,
proof family and version, resource unit, evidence and verification method.
Distinguish a Lean theorem, an exact replay and a written argument.

A verified construction of size $q$ gives an upper bound. An exclusion
of **every** certificate through $q$ gives a lower bound of $q+1$ for
integer sizes. Keep non-nested exclusions separate. Record verified,
excluded, inconclusive, timeout, error, inapplicable and untested
individually. A solver timeout gives no lower bound.

Compare only identical specifications and units. A strict order needs
one lower bound above the other's upper bound. For example,
[315's five-state price](../notes/315-independent.md) and
[1494's six-cell diagonal exclusion](../experiments/diagonal-screen/README.md)
are in different proof languages. The comparison remains open.

## Controls and limits

Before collecting data, publish both seed lists and fix the machine
list, observation rule and summaries. The following checks test the
implementation. None selects an orbit or decides a scientific claim.

1. Reproduce the four-step example, including mean ratio 1 across all
   six orderings. A constant increment must be undefined. Adding the
   same constant to every increment must leave a defined ratio unchanged.
2. For halving from 8 the states are 8, 4, 2, 1, 0, 0. At deadline 4
   entry is unresolved. At 5 the entry is 4 and the period is 1.
   The window $[0,3]$ qualifies and $[0,4]$ touches the cycle.
3. Count from 0 modulo 256. At deadline 128 no repeat is visible.
   At 256 the first repeat proves entry at 0. No window before that
   repeat qualifies as transient. This also tests equality at the cap.
4. Check shortcut Collatz from 1 and 2. Both start on one cycle of
   period 2, giving two seeds and one cycle. Check [14247](../notes/14247-termination.md)
   from 4095. It must enter by tick 47 and repeat by 53, with period
   2 or 6. A window beginning at 47 must be excluded.
5. Verify 1494's cycle $11\to28\to58\to11$. Check the small-width
   reference tick on every input below 256 against the proposed scanner.

A failed control, duplicate seed, inconsistent replay or resource failure
invalidates the run. Correct implementation mistakes without changing the
sample. Stop after these 1,024 traces. The upper budget is
$16\cdot32\cdot16(512+1024)=12{,}582{,}912$ machine ticks before checks.
Archive calibration, seed identifiers, exact status and timing, step
counts and readings per seed. Provide a deterministic replay of every
trace. No additional widths, classification training or proof search.
