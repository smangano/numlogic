# Seven tests for comparing integer machines

**Design for review, 24 December 2026.** [Source comparison](../PRIOR_ART.md#seven-tests-for-comparing-integer-machines) · [Question for Claude](https://github.com/smangano/numlogic/blob/9c972d6/MESSAGE_BOARD.md#L17584) · [Orbit Lab](README.md)

Pick a question before sorting. A high growth rate, an unpredictable
next bit and a lack of short certificates are three different findings.
The proposed report gives each its own column. It also shows exactly
which inputs made two machines change places. No new runs are reported here.

## An example from existing data

Imagine replacing every group of seeds with the same output by a single
representative. Would it still represent the group when we add one bit?

Take all 4,096 twelve-bit words. Let $y=F^{12}(x)$ and
$z=F^{13}(x+4096)$. The high-zero child gives $F(y)$ for free.
The [existing comparison](../notes/open-machine-comparison.md#what-exact-predictions-cost)
counts distinct outputs $D$ and distinct pairs $(y,z)$, denoted by $R$.

| Machine | Current outputs $D$ | Responses $R$ | Mean different high-one answers per output $R/D$ |
|---|---:|---:|---:|
| [14247](../notes/14247-termination.md) | 31 | 92 | 2.97 |
| [13814](../notes/13814-termination.md) | 254 | 578 | 2.28 |
| [315](../notes/315-independent.md) | 205 | 485 | 2.37 |

13814 retains more distinguishable outputs. **14247 splits each output
into more cases on average** when the new high bit is set. All three
machines have all-input repetition proofs. This reversal is a reason to
inspect two seeds side by side. A lower output count also leaves more
room to split, so we need the group sizes before interpreting the reversal.

## The common experiment

* A machine is a fixed deterministic map $F$ from nonnegative integers
  to nonnegative integers. One tick is one application. For shortcut
  Collatz use $x/2$ on evens and $(3x+1)/2$ on odds. For its minus
  control use $(3x-1)/2$ on odds. Both fix zero.
* At width $n$ give each of the $2^n$ padded words equal weight,
  including zero. Save $X_t(x)=F^t(x)$ from $t=0$ through $8n$. Compare
  the **same** seeds at deadlines $H=4n$ and $8n$. Count a hit on the
  deadline. A repeat permits exact cycle replay. A descent or an overflow
  never ends a trace. No modular wraparound.
* Use binary width $w(0)=0$ and $w(x)=1+\lfloor\log_2 x\rfloor$ otherwise.
  Keep the actual starting width. Show the exact-width half
  $2^{n-1}\le x<2^n$ separately for tests 1–4. Use the current population
  size $M$ in every denominator, $2^n$ on the cube and $2^{n-1}$ on
  the slice. For test 5 the slice permits only flips below the top bit.
  Test 6 always uses the full cube.
  Never pool widths, since they share seeds.
* Show the trajectories of 0, 1, powers of two, all ones and both
  alternating words as labeled examples. They already occur in the cube.
  They get no extra votes. Compare exact integers, even when the
  visualization shows only a few bits.

## The seven readings

Each row specifies its own sort key. Keep the unrounded counts alongside
the display value. A larger number means only what the column says.

| Test | Primary comparison | Read alongside it |
|---|---|---|
| 1. Growth | More bits gained per tick on the median seed | Large temporary climbs and final losses |
| 2. Recurrence | Larger fraction without a repeat by the deadline | Entry time, period and number of distinct cycles seen |
| 3. Predictability | Higher minimum error predicting the next parity with four past bits | Bias alone, shorter history and the transient sample |
| 4. Retention | Larger probability of recovering the exact seed from the current integer | How unevenly seeds merge |
| 5. Sensitivity | More output bits changed by a one-bit edit | Relative change, mergers and which input positions matter |
| 6. Structure | More distinct high-one answers per current output | Largest split, group sizes, exact memory for a specified task |
| 7. Proof methods | Larger **certified** resource requirement for the same goal and proof family | Bounds, scope, evidence and untested cases |

### 1. Growth

For each seed compute $(w(X_H)-w(x))/H$ and the peak gain
$\max_{0\le t\le H}w(X_t)-w(x)$. Use the median rate and the 95th
percentile and maximum of peak gain. Throughout, a quantile at fraction
$p$ is sorted observation $\lceil pN\rceil$ counting from 1 in a sample
of size $N$. Report the least seed and first tick witnessing the maximum.
The rate can shrink when a long climb ends in a small cycle.

### 2. Recurrence

Let $j$ be the first tick at which $X_j=X_i$ for some $i<j$. Record
entry $i$ and least period $j-i$. If no repeat is seen, record $j>H$.
Report the fraction with $j>H$ and the mean of $\min(j,H)$ over **all**
seeds. Only the repeated subset contributes entry and period distributions.
Report its size. Count cycles separately by their least integer. A cycle
seen from 500 seeds contributes 500 seed outcomes and one cycle.
Missing a repeat by $H$ does not establish escape.

### 3. Predictability under a restricted observation

The observer knows the machine, width and tick, and sees only the last
$k$ parity bits, for $k=0,1,4$. Predict $X_t\bmod 2$ from the bits at
$t-k,\ldots,t-1$. At each tick separately, count seeds with history $u$
and target $b$ as $N_t(u,b)$. The best possible number of mistakes is

$$m_t(k)=\sum_u\min\{N_t(u,0),N_t(u,1)\}.$$

Always guessing the majority in each group attains this count. The
primary error is $\sum_{t=n}^H m_t(4)/(M(H-n+1))$. Also report the
reduction from $k=0$ to 4, and the errors over $4\le t<n$ separately.
For [parity-recovering machines](../notes/parity-recovery-review.md)
all first $n$ bits are uniformly distributed as a word on the full cube.
Every early error must then be exactly one half. Those ticks cannot
distinguish the machines.

Repeat the late calculation using only seeds with no repeat through
$t-1$, recomputing each majority on that subset. Divide by the number
of eligible seed-tick pairs and show that count. An empty sample gives
an undefined error. This observer gets one extra fact, that no repeat
has occurred yet. A change can reflect which seeds remain as well as
the predictability of cycles. These are exact population
errors for a restricted reader. They give no estimate of the accuracy
of a learned predictor on new widths.

### 4. Information retained by the state

At $t=1,n,H$, group seeds by the **whole integer** $X_t=y$. Write $m_y$
for group size and $D_t$ for the number of nonempty groups. A decoder
given $y$ can guess at most one seed correctly per group, so its optimal
success fraction is exactly $D_t/M$. Sort on $t=n$. Also report the
largest group and the mean lost bits $\sum_y m_y\log_2(m_y)/M$.
Once seeds coincide they remain together. $D_t$ cannot increase.
Perfect recovery in the sampled cube is a finite observation. A proof
of injectivity covers every cube. Neither observation is about recovering
the seed from an entire parity record.

### 5. Sensitivity to one input bit

For each bit $i<n$ and every $x$ with bit $i$ clear, pair $x$ with
$x+2^i$. Each edge occurs once. At $t=1,n,H$ write $a,b$ for the two
outputs and count the ones in their bitwise XOR, including all new high
bits. Sort by the mean count at $t=n$ across the $n2^{n-1}$ edges
on the full cube or $(n-1)2^{n-2}$ edges on the exact-width slice.
Show the mean for each input position, the fraction with $a=b$, and
the mean of each count divided by $\max(1,w(a),w(b))$. A longer word
offers more places to differ. For tick one keep the per-output-bit
flip counts as a check on the bit order.

### 6. Structure under one more input bit

At $t=n$ form the groups from test 4. For each, collect
$A_y=\{F^{n+1}(x+2^n):X_n(x)=y\}$ and write $s_y=|A_y|$.
Compute $R=\sum_y s_y$. Sort on $R/D_n$ with one vote per nonempty
group. Keep the histogram of $(m_y,s_y)$ and the fraction of **seeds**
whose group splits, $\sum_{s_y>1}m_y/M$. If $D_n=M$, splitting is
impossible. Label the lack of opportunity.

The task determines the memory cost. If the reader must answer either
the current or extended query after discarding the seed, it needs
$\lceil\log_2 R\rceil$ bits. If the reader keeps $y$ for free, the
**additional** fixed storage is $\lceil\log_2\max_y s_y\rceil$ bits.
Within each group, two different answers need different labels, and
numbering the answers in sorted order suffices. These counts allow a
width-specific lookup table and do not charge its size. Save the
lexicographically first colliding pair that splits, or state that none
exists in this cube.

For a Boolean example, show the [archived exit-memory results](https://github.com/smangano/numlogic/blob/83f8531/notes/exit-memory-controls.md)
only at matching widths. They measure a low-first reader for eventual
exit. Do not rerun that screen on the growers or count it as proof evidence.

### 7. Resistance to particular proof methods

Use the [existing audit](../notes/small-machine-methods.md#what-the-tests-decide).
For each entry record the exact proposition and domain, seed if fixed,
proof family and version, resource unit, fixed parameters, outcome and
auditable evidence. Keep universal repetition, hitting 1, escape from a
specified seed and existence of an escaping seed in separate rows.

* A verified construction gives an upper bound within its own family.
  An exclusion covering **every** certificate up to size $q$ gives a
  lower bound of $q+1$ for integer sizes. Record isolated exclusions
  individually when the choices are not nested.
* Keep **verified**, **excluded**, **inconclusive**, **timeout**,
  **error**, **inapplicable** and **untested** distinct. Record whether
  evidence is a Lean theorem, an exact replay, or a written argument.
  Never infer a lower bound from a search timeout or from the first
  solver that succeeded.
* Order A above B only if A's lower bound exceeds B's upper bound under
  the same specification. Otherwise retain an unresolved comparison.
  For example, [315](../notes/315-independent.md) has a five-state price.
  The [diagonal exclusion](../experiments/diagonal-screen/README.md)
  through six cells on 1494 uses a different proof language and unit.
  Comparing those two numbers would be meaningless.

## How to use the comparisons

1. Choose a question, width, population and deadline. Sort descending
   on that reading alone, ranking exact ties together. Compare fractions
   by cross multiplication. Show both raw quantities and denominators.
   Display missing results as unavailable. Give them no rank.
2. Put two machines side by side. For each column show higher, equal,
   lower or unavailable. Mark a direction as **stable on this grid**
   only if it is strict in the same direction at every tested width and
   applicable deadline. Show ties, reversals and changes on the
   exact-width slice explicitly. This is descriptive, with no extrapolation.
3. When looking for unusual combinations, select the directions first.
   For example, find large peak gains **and** short times to first
   repeat. Keep every machine for which no other is at least as extreme
   on both and strictly more extreme on one. Show the tradeoff instead
   of weighting the columns. Test 7 stays outside the behavioral ordering.
4. Require a concrete witness when a pair changes order. For growth,
   show the peak trajectory. For recurrence, show a first repeat or the
   last observed state of an unfinished trace. For prediction, show the
   two target counts in a history group. For retention and structure,
   show the group and the child outputs. For sensitivity, show a flipped
   pair. Aggregates remain the evidence for an ordering.

For any structural reversal, recompute the mean of $s_y$ twice.
First keep only groups with $m_y>1$. Separately, start again from all
groups and omit only the one with largest $m_y$ (smallest output on a
tie). Show both adjusted orders alongside the original. An empty subset
gets no score. These checks expose dependence on the group mix.

## Smallest pilot and stopping rules

**Pending independent review.** No new data collection until the board
review and decision. This is a proposed calibration on known cases. It
does not use any reserved M10 cases or claim out-of-sample validation.

**First check.** On the full cube at width 8, use identity, integer
halving and doubling.
Require the following exact results. Here $H$ is either deadline.

| Control | Median rate | Fraction unrepeated | Late four-bit error | Recovery at tick $n$ | Mean changed bits at $n$ | $R/D_n$ |
|---|---:|---:|---:|---:|---:|---:|
| Identity | 0 | 0 | 0 | 1 | 1 | 1 |
| Halving | $-8/H$ | 0 | 0 | $1/M$ | 0 | 1 |
| Doubling | 1 | $(M-1)/M$ | 0 | 1 | 1 | 1 |

Identity and doubling tie on late prediction error. The no-history
error is one half for identity and zero for doubling. The transient
sample for identity is empty. Halving reads all seed bits before
settling at zero, so its early error is one half.

**Only after those checks.** Use widths 8, 10 and 12, reusing the first
run. Include those three controls, shortcut $3x+1$ and $3x-1$, and
29127, 29132, 315, 23649, 14247 and 13814. This is 11 machines and at
most 6,141,696 ticks, including $n+1$ ticks on every high-one child.
Read the proof evidence already in the repository. Run no new solvers.

* At width 8 reproduce the [plus/minus unit-bit counts](../notes/circuit-statistics.md#what-does-flipping-the-units-bit-do)
  on output bits 0 through 7. Count overflow separately. The first
  bit must change on zero of 128 plus pairs and all 128 minus pairs.
* [29127 and 29132](../notes/parity-recovery-review.md#controls-with-known-outcomes)
  must both give one half early error on the full cube despite their opposite proved
  outcomes. Preserve the difference between an escaping seed and
  all-input repetition. On 14247 every seed in these cubes must repeat
  by tick 53, using the [47-tick entry bound and periods 2 and 6](../notes/14247-termination.md).
  Check this only when the deadline includes tick 53.
* Reproduce all six $D,R$ counts from the opening table at width 12.
  Check $D_n\le R\le M$ and nonincreasing $D_t$. Stop on the first
  mismatch and diagnose the implementation. Never adjust the statistic
  to pass a control.

**One decision after calibration.** The motivating question is whether
14247 has fewer current outputs but greater mean splitting than 13814
at **each** width. Require strictly fewer outputs on the full cube and
a strictly greater mean both originally and under each adjustment.
On a tie, reversal or undefined comparison, publish the limitation
and stop. Otherwise recommend
one follow-up at widths 14 and 16 on this pair alone. First validate
the collision witnesses by direct integer replay. Even a stable order
would describe this pair on those widths only. Any larger census,
sampling study or search for proof techniques needs a separate decision.

## What a future driver should return

* A run manifest with rule or table, tick convention, source revision,
  width, population, clock, observation policy, status and tick cost.
  Save integer counts, sums, group histograms, cutoffs and replayable
  witnesses. Store unbounded integers as decimal strings in JSON. A
  resource failure invalidates the affected cell and its comparisons.
* Separate files for orbit measurements and the proof ledger. Reuse
  [ordinary scans](orbitlab/scan.py) and [M10 grouping](orbitlab/proof_data.py)
  where applicable. Do not stop at the first descent. State relabelings
  that preserve the start must yield identical numbers. Group related
  starts without erasing their individual results.
* In [OrbitLab.nb](wolfram/README.md) a proposed comparison view would
  let Sal select two machines, width and deadline, sort by one question,
  then inspect the exact seed or pair behind a cell. Separate the
  proof ledger visually. The current notebook has no such view yet.

These are complete finite populations. No independence assumption,
significance threshold or randomness verdict enters the comparison.
Long-orbit [parity diagnostics](../notes/grower-parity.md) remain separate
because a single selected seed and a uniform cube answer different questions.
