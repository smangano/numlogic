# Machine 11286 · what one bit count reveals

28 December 2026 · [Research question](open-scanner-review.md#1-a-single-escape-witness-on-11286) · [Prediction and proof limits](11286-history.md) · [Leading bits](11286-top-spacing.md) · [Powers of two](11286-power-cycles.md)

**The orbit of 11 is still undecided.** The [permutation theorem](../lean/SmallMachinePermutation.lean) leaves two possibilities for each seed. It returns to itself, or it eventually leaves every finite set. I pursued the second possibility for $11\to16$. The strongest results concern a count whose unboundedness is equivalent to escape, and a limitation on using a fixed amount of its history. No finite sample of large counts proves escape.

Let $F$ denote one tick. The scanner reads from the low end, begins in A and continues on high zeros. Entries are next state and output bit. The tick drops the first output.

| State | Read 0 | Read 1 |
|---|---|---|
| A | A, 0 | B, 1 |
| B | A, 1 | C, 0 |
| C | B, 0 | A, 1 |

Count an event whenever the scanner is **in C at position $i$ and the input bit at $i+1$ is one**. Call the number of events $D(x)$, including any overlapping events. Put $D_i=D(F^i x)$. For example, 11 has low-first bits `1101`. We enter C at the third bit and the following bit is one, so $D(11)=1$. Here are the first observations on the candidate orbit.

| $i$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $F^i(11)$ | 11 | 16 | 24 | 36 | 54 | 17 | 25 | 37 | 55 | 74 | 111 | 158 | 221 | 299 |
| $D_i$ | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 0 | 2 |

## Main findings

1. **Exactly five counts are needed to bound the next.** Four leave every possibility open. Five give $2D_5\le 6+9\sum_{i=0}^4D_i$, with both constants sharp in the sense explained in the [proof](11286-history.md). No fixed number of future counts bounds the preceding one. Lean checks the sharp law and its witnesses.
2. **Fixed histories can mimic arbitrary changes.** For every finite list of integer offsets, adding a sufficiently large common constant to all of them gives an attainable list, for every larger shift too. The [written argument](11286-history.md#any-finite-pattern-after-a-common-shift) rules out every globally monotone nonconstant polynomial score of the last $h$ counts for every fixed $h$. It also rules out every such monotone score with finite sublevel sets, regardless of its formula.
3. **A fixed ceiling is decidable.** For each $K$ there is a computable horizon after which staying at $D\le K$ guarantees a cycle. There are only finitely many such cycles, and their members can all be listed. Sharp horizons at $K=0,1,2$ are **13, 31, 128** observations. The general argument below uses the [spacing lemma](11286-top-spacing.md) and a finite graph check.
4. **Escape requires frequent arbitrarily high counts.** For every fixed $K$, in every sufficiently long stretch of an escaping orbit at least a fraction $2/5-o(1)$ of the rows have $D>K$, uniformly in the starting time. Conversely no periodic orbit can do this for every $K$. A stronger finite-interval bound at $K=0$ has exactly six exceptional cycles. These are computer-assisted results. The finite data for the frequency theorem are external to Lean.

## Why count these events?

Write $G(z)=z\mathbin{\mathrm{xor}}\lfloor z/2\rfloor$ for ordinary binary Gray encoding. Define $R$ by using the same state transitions as 11286, copying each input bit in A and B and flipping it in C, **without** dropping the low bit. This is the raw scan of code 4986. The [Lean factorization](../lean/SmallMachine11286Gray.lean) gives

$$F=G\circ R.$$

Indeed the $R$ emission is the indicator that the new state differs from A. The raw 11286 emission is the change of that indicator. Dropping its first bit gives adjacent XORs. For example $11\to31\to16$ under $R$ then $G$.

**Complete classification of $R$ alone.** If $D(x)=0$, then $R^2(x)=x$. If $D(x)>0$, repeated $R$ escapes. To locate the first event, read from the low end and skip the tokens `0`, `10`, `1100` and `1110`. Each resets the state and does not fire. The first other token is `1101` or `1111` and gives an event. Zero padding makes this parser total. Call the first case *quiet* and the second *active*.

The two four-bit quiet tokens interchange under $R$ and leave the rest to a fresh copy of $R$. The active tokens have low values 11 and 15. On either one, two applications restore the low four bits, and the action on the next $n$ bits has exact period $2^n$. In symbols for $a=11,15$,

$$
\left\lfloor R^{2t}(a+16z)/16\right\rfloor\equiv z\pmod {2^n}
\quad\Longleftrightarrow\quad 2^n\mid t.
$$

The proof in `high_period` tracks the parity of the counts of A, B, C in a composition of raw scans. Squaring and passing up one bit preserves the condition that forces a flip, doubling the period. The [parser proof](../lean/SmallMachine11286Firing.lean) connects this directly to the actual event count.

**Why this does not solve 11286.** The known [16-cycle through 145594580](11286-boundary-cycles.md) consists entirely of active rows. Lean checks the least period and the all-time statement in `escaping_factor_cycle`. Even seeing an active value at every tick allows a cycle of the composite.

## Why a fixed ceiling always has a finite test

Fix $K$. First recognize the seeds for which the first **five** counts are at most $K$. This intermediate set can be infinite. Its words lie in a *bounded language*, a finite union of families made by repeating finitely many fixed blocks in a fixed order with independent exponents.

To see this, run five staggered copies of the scanner as in the [five-count construction](11286-history.md#five-completely-free-observations). Ignore the first five input columns, which have only finitely many possibilities. Afterward each physical column supplies one bit to every layer. At most $5K$ columns can contribute an event. Between those columns all five layers use the event-free graph. Its full $5^5=3125$ possible modes include exactly 15 vertices on directed cycles. Their input words, up to rotation, are

```text
0      1000      1100      101110
```

Every vertex on a cycle has exactly one outgoing edge within its strongly connected component. See `five_cycles` in the [verifier](../experiments/SmallMachine11286Multiplicity.py). Thus a path enters each component at most once, makes any number of complete laps, and takes one of finitely many exits. Isolated vertices outside cycles contribute only finitely many connecting paths. This proves the bounded-language claim for each event-free segment. Concatenating a bounded number of these with the interrupted columns preserves it.

Now take $T$ consecutive **distinct** rows with all counts at most $K$. At least $T-4$ rows begin one of those five-row segments. By the [uniform finite spacing estimate](11286-top-spacing.md#consequence-for-every-fixed-list-of-blocks), at most $T/2+C_K$ rows can do so, with a computable $C_K$ independent of the seed and the width. Hence $T\le2C_K+8$. Any longer such interval contains a repeated integer. Injectivity then puts the original seed on that cycle. The entire period was observed under the ceiling.

This gives an algorithm even without calculating the very large $C_K$. Let $L_0$ contain all inputs and compute

$$
L_{n+1}=\{x:D(x)\le K,\ F(x)\in L_n\}.
$$

Each language is regular. Track the original scanner, a counter capped at $K+1$, and the old reader on the emitted bits after skipping the first. Flush on high zeros, keep word endings exact, and minimize. Stop at language equality $L_{n+1}=L_n$. Equality gives closure and the distinct-row bound guarantees termination. At stabilization the language represents only finitely many integers, since a period $p$ bounds the width by $12^p$ by [top spacing](11286-top-spacing.md). Remove zero padding to enumerate them.

### The first three exact cutoffs

| Ceiling $K$ | Sharp number of observations | Integers | Cycles | Minima added at this ceiling | Unique last failure |
|---:|---:|---:|---:|---|---:|
| 0 | 13 | 2 | 2 | 0, 1 | 14 |
| 1 | 31 | 40 | 7 | 2, 8, 21, 23, 138 | 64 |
| 2 | 128 | 52 | 9 | 2302, 48682 | 472 |

A last failure satisfies the ceiling for one observation fewer, then exceeds it. The [C++ verifier](../experiments/SmallMachine11286Ceilings.cpp) computes the languages at the listed depths and the preceding depths, checking every quotient transition and acceptance label. The largest intermediate graph has 5,084,056 states before reduction, 2,403,520 at the peak after reduction. The [second pass](../experiments/SmallMachine11286Ceilings.py) unrolls all paths of the [six final graphs](../results/11286/ceilings.txt) up to their terminal padding, verifies $F$ permutes each final list and checks every last failure. No width cutoff is used. For $K=0$, Lean also proves the complete upper bound. For $K=1,2$ Lean checks the lower-bound examples, with the exhaustion external.

**The near miss at 11.** The unique 127-observation stretch that just fails at ceiling two begins at 472. At time 29 it reaches 11. At time 127 it reaches 43794 with count three. So the stretch through 11 is globally longest here. The tempting induction already fails at ceiling three. The maximal stretch containing 11 has length 150, from 1798 until just before 1228122. The stretch containing 128 has length 174, from 7169 until just before 14326. The endpoints and the comparisons are certified by `threshold_examples` and `longer_at_three`.

## How often do large counts have to occur?

For a fixed $K$, write a one at time $i$ if $D_i\le K$. A mask specifies required ones in chronological order, with zero standing for a wildcard. Two different mask lists prove two different statements. The lists were found by looking for positive-score loops in the time sequence, then testing their subwords against the scanner. The proofs require only the lists and the checks below.

**For every fixed ceiling on an escaping orbit.** Use the [95 masks](../results/11286/multiplicity-masks.txt) of length at most 15. For each mask, require events to be absent on monitored layers between interruptions. Unmonitored layers simply run the usual three-state scan. The same argument as for five consecutive rows gives at most $K$ times the number of monitored layers in interrupted columns. Every mask has only simple cycles in the graph between interruptions.

For clarity, the [verifier](../experiments/SmallMachine11286Multiplicity.py) does not need to build every product graph in full. It adds layers from earliest to latest and labels an edge by the latest **emitted** bit. At a given state, distinct legal input bits always give distinct output labels. After each layer the program removes edges outside strongly connected components and merges vertices with identical future labeled paths. Any closed walk in the original full graph projects to a closed walk on every earlier layer. Its edges therefore survive each removal, and the quotient preserves their labels under a consistent map on vertices. If two different choices at a vertex both belonged to closed walks, both would still occur with different labels at the same final vertex. The check finds no such pair. The bounded-language conclusion is applied to the original graph, including its transient connections.

The union of the matching seed languages thus has zero upper density on every escaping orbit, uniformly over the position of the interval. Let $r$ be the number of matching starts in a length-$T$ interval. Give a low count charge $+2$ and a high count charge $-3$. On intervals avoiding the masks, a 411-state reader stores all unmatched tails of masks that have started. It verifies an upper bound of 11 on the total charge by a potential on every allowed edge. Splitting at the $r$ marked positions leaves at most $r+1$ clean stretches. Therefore, with $A_K$ the number of observations above $K$,

$$
2T-5A_K\le 11(r+1)+2r,\qquad r=o(T).
$$

In particular, for an escaping orbit the infimum over starting times of the mean of $D$ on a length-$T$ interval tends to infinity. The argument works in both time directions by bijectivity. Conversely even an unbounded subsequence of $D$ precludes a cycle, hence proves escape. The missing step is producing such a subsequence on a specified orbit.

### A sharp additive constant for active observations

Let $A_0$ be the number of active rows in any interval of $T$ observations. Off six explicitly known cycles,

$$
A_0\ge \frac{2T}{5}-8.
$$

The additive constant eight cannot be lowered at this slope. Starting at 449, the first 60 observations have exactly 16 active rows. No optimality claim is made for the asymptotic slope. The exceptions, listed as (minimum, period, active rows per lap), are $(0,1,0),(1,1,0),(2,13,1),(8,4,1),(21,4,1),(23,9,2)$. These and only these cycles have active frequency below $2/5$.

* Use a separate list of [154 masks](../results/11286/quiet-masks.txt). Their avoidance reader has 643 states and bounds the charge of every mask-free interval by 14. For each mask the staggered scanner starting at the actual low edge now has only finitely many accepted integers. Any valid input can be extended by zero padding to the fresh all-A state. Keep only paths capable of reaching that state. Exhaust paths until only the terminal padding loop remains. The union consists of 943 integers, of which 27 are on the six exceptional cycles.
* For each other marked point $z$, cut immediately before $z$. Sum the charges backward starting at its predecessor, and forward starting at $z$. Stop each side when its sum reaches $-40$ or lower. This takes at most 102 observations backward and 120 forward. In all 916 cases the two maximum partial sums, including zero, add to at most 40.
* Induct on interval length. An interval with no marked point costs at most 14. Otherwise cut at any marked point in it. A short side costs at most its checked maximum. If the side reaches its stopping point, its remaining interval is shorter than the whole and costs at most 40 by induction. Thus that side costs at most zero. The total is at most 40, proving the bound.

[Lean](../lean/SmallMachine11286Frequency.lean) checks this last induction **conditional on** the two external certificate obligations, exclusion of the six cycles, and the sharpness example. The [principal verifier](../experiments/SmallMachine11286Frequency.py) and [independent audit](../experiments/SmallMachine11286FrequencyAudit.py) agree on all 154 sets of integers. The audit tests $R^2(x)=x$ directly, traverses accepted paths backward and uses a literal 14-bit suffix register for mask avoidance.

## The original separator test

A forward-closed set containing 16 and omitting 11 would prove escape from 11. I allowed an arbitrary membership decision on a deterministic reader's final state **and every exact transition count**, reading the canonical binary digits in either direction. This includes all signed additive counters with an end test and no tests during the scan. See [the original proposal and related methods](open-scanner-review.md#1-a-single-escape-witness-on-11286).

No such separator exists with at most six reader states. Alternate a genuine tick with substitutions that preserve the summary. For a one-state reader, for instance,

$$
16\to24\sim18\to27\sim29\to11.
$$

The two substitutions preserve the number of zeros and ones. They are logical implications about membership, **not** orbit steps. Every candidate set must include 11. [Lean](../lean/SmallMachine11286Counts.lean) verifies all three-state tables in both directions, including unused states. The [C++ exhaustion](../experiments/SmallMachine11286Counts.cpp) extends this to six states, identifying tables up to renaming in order of discovery. All contradictions fit in 13 bits low-first or 14 bits high-first. The [output](../results/11286/readers.txt) includes 5,931,540 reachable six-state tables per direction. Only positive words are needed.

## Decision

Stop increasing the reader budget or the event ceiling as a route to settling 11. Each fixed ceiling has a finite answer, and the fixed-history obstruction survives at every order. Both facts are compatible with 11 lying on an extremely long cycle that reaches very high counts. A genuinely different argument needs to connect successive record counts **on the same orbit**, or exploit additional information such as where the events occur. The [parity-run analysis](11286-power-cycles.md) excludes a single pair of runs for all powers of two except 8. The candidate through 16 could still return after many pairs.

## Replay

Run from the repository root in Bash or Zsh. Use Python 3.10 or newer with assertions enabled.

```sh
python3 -B tools/lake_roots.py --check
lake build --wfail SmallMachine11286{Counts,Gray,Firing,Freedom,Prediction,Frequency}
for m in SmallMachine11286{Counts,Gray,Firing,Freedom,Prediction,Frequency}
do
  lake env leanchecker "$m" || exit 1
done

for f in Profiles PowerCycles Frequency FrequencyAudit Multiplicity Ceilings
do
  python3 -B "experiments/SmallMachine11286$f.py" || exit 1
done

c++ -std=c++17 -O3 -Wall -Wextra -Werror experiments/SmallMachine11286Ceilings.cpp -o /tmp/ceil11286
/tmp/ceil11286 | diff - results/11286/ceilings.txt
c++ -std=c++17 -O3 -Wall -Wextra -Werror experiments/SmallMachine11286Counts.cpp -o /tmp/count11286
{ /tmp/count11286 6 0 && /tmp/count11286 6 1; } | diff - results/11286/readers.txt
```


All six modules passed `leanchecker`. The following 19 checks report only subsets of `propext`, `Classical.choice` and `Quot.sound`. In particular, the hypothesis `Certificate` on `frequency` is an explicit parameter and does not appear as an axiom.

```sh
lake env lean --stdin <<'LEAN'
import SmallMachine11286Counts
import SmallMachine11286Prediction
import SmallMachine11286Frequency
#print axioms SmallMachine11286Counts.forced_return
#print axioms SmallMachine11286Counts.escape_of_separator
#print axioms SmallMachine11286Gray.factor
#print axioms SmallMachine11286Gray.high_period
#print axioms SmallMachine11286Gray.dichotomy
#print axioms SmallMachine11286Gray.escaping_factor_cycle
#print axioms SmallMachine11286Firing.multiplicity_pos
#print axioms SmallMachine11286Firing.threshold_examples
#print axioms SmallMachine11286Firing.longer_at_three
#print axioms SmallMachine11286Firing.every_six
#print axioms SmallMachine11286Firing.thirteen_iff
#print axioms SmallMachine11286Freedom.five
#print axioms SmallMachine11286Freedom.constant_price
#print axioms SmallMachine11286Prediction.predict
#print axioms SmallMachine11286Prediction.forward_counts
#print axioms SmallMachine11286Prediction.backward_counts
#print axioms SmallMachine11286Prediction.intercept
#print axioms SmallMachine11286Frequency.frequency
#print axioms SmallMachine11286Frequency.sharp
LEAN
```
