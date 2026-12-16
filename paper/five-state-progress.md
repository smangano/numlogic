# How much memory does it take to certify progress?

Research notes for the alternative five-state machine U, 16 December 2026

**Two Lean-checked separations.** Both compare a finite control with the
same kind of device given one nonnegative integer counter. The observation
and the obligation are fixed within each comparison. The counter can
change by at most one per symbol.

| Question about U | Finite control alone | With one counter |
|---|---|---|
| From successive parities, can it certify a drop in binary length for every seed above 1? | No, even with unlimited waiting time | Yes, exactly at the first drop |
| Can it check membership in finite sets that contain every subsequent iterate, starting at time zero? | No, even with arbitrary names for the sets and nondeterministic choices | Yes, with 11 control states and at most one change of counter direction |

The first row measures an online test. The second supplies a new route
to the convergence theorem. The two rows have different inputs. Neither
says every possible proof of convergence needs a counter.

## 1. Why this machine makes a good test

The [rule](../SmallMachineFiveArithmetic.lean) is `rule true`. It halves
an even input. On an odd input, discard the low one, then scan the
remaining bits from low to high starting with carry 2. Emit the parity
of the sum of the current bit and carry. A one resets the carry to 2.
A zero decreases it by one until it reaches zero. Continue through the
zero tail to discharge the carry.

Let $w(x)$ denote the number of significant binary digits of $x>0$.
Every odd tick gains one digit, and every even tick loses one. In
particular, if $o$ of the first $t$ ticks are odd, then

$$
w(U^t(x))-w(x)=2o-t.
$$

The [width identity](../SmallMachineU.lean) alone doesn't tell us which
parity sequences occur. The [trace proof](../SmallMachineUTrace.lean)
shows that **every finite word occurs**. Indeed two seeds have the same
first $t$ parities exactly when they agree modulo $2^t$. Lifting a
residue to the next width gives two choices that preserve the old
parities and differ in the next parity. This is precisely the uniform
one-bit extension that motivated the project. It lets us convert a bad
finite test sequence into an actual positive seed.

### A five-bit example

For $x=31$ the first five ticks all increase the width.

| Ticks elapsed | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 11 | 16 | 17 | 20 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Value | 31 | 47 | 71 | 171 | 257 | 642 | 321 | 512 | 16 | 8 | 1 |
| Width | 5 | 6 | 7 | 8 | 9 | 10 | 9 | 10 | 5 | 4 | 1 |
| Excess before alarm | 0 | 1 | 2 | 3 | 4 | 5 | 4 | 5 | 0 | alarm | alarm |

At tick 16 the value is already smaller than 31. The question we chose
is stricter. At tick 17 it has lost a binary digit for the first time.
A sound monitor which must handle all seeds through five bits needs
exactly eight states under the convention below.

## 2. Monitoring an actual orbit

A deterministic device reads one symbol per tick, odd or even, with
no end marker. A designated state or set of states signals success.
There is no copy of the seed, clock, or past input available for rereading.

* **Soundness.** Whenever it signals on a seed above 1, the current or a
  previous iterate must have had smaller width than the seed.
* **Liveness.** For each required seed it must signal at some finite time.
  There is no deadline. It may miss the first drop and signal after a rebound.

For the exact result, the start is fixed and **soundness is global**,
even on seeds where we make no demand for liveness. We relax both
conventions separately below.

### Exact cost

Fix any collection $S$ of required seeds above 1. The
[budget theorem](../SmallMachineUProgress.lean) proves that a budget
of $h+3$ states suffices if and only if, for every seed in $S$, the
excess width never exceeds $h$ before the first drop. Thus the exact
minimum for a nonempty collection with a finite maximum rise $H$ is
$H+3$. An unbounded rise rules out every finite budget.

**Upper bound.** A [counter](../SmallMachineUCounter.lean) starts at zero.
Increment on odd. On even, decrement a positive counter or signal
permanently if it is zero. The width identity proves exactness. With
a cap $h$, use states $0,\ldots,h$ and two additional states for success
and permanent silence on overflow. Discarding the excess on overflow
and then counting down could produce a false alarm.

**Lower bound.** Consider any history with no drop so far and a current
excess $h$. Liveness on this seed implies some path from the current
state to an alarm. A shortest such path has no repeated state. If it
were at most $h$ ticks long, no drop could have occurred by its end.
Even if the original seed follows a different continuation, the whole
alternative history occurs on another seed. Global soundness forbids it.
The path therefore uses at least $h+2$ states including its endpoints.

One more state must exist. After $q$ consecutive odd symbols a $q$-state
sound device cannot have any path to an alarm. A shortest path would
have length at most $q-1$ and give the same contradiction. This silent
state is absent from every successful path. The proof allows any
transition table and any alarm set. See [excess_cost](../SmallMachineUAlarm.lean).

**For all widths through $N\ge2$.** Every positive $N$-bit orbit fits
within $2N$ bits by the certificate below. The [Mersenne seed](../SmallMachineUMersenne.lean)
$2^N-1$ attains this bound in $N$ odd ticks. Consequently the minimum
is **$N+3$ states**, or $\lceil\log_2(N+3)\rceil$ bits to encode the
state. The quantity growing linearly here counts states.

### Two ways to help the designer

1. **Redesign for each width and allow false alarms on larger inputs.**
   Even if a fixed-start monitor is only required to be sound and live
   for $1<x<2^N$, it needs $2q\ge N$. If $N>2q$, take a Mersenne seed
   of width $q+1$. After $q$ odds a shortest path to an alarm requires
   at most $q-1$ further ticks. The resulting word is realizable by
   a seed above 1 of width at most $2q+1$, still inside the promise.
   That seed cannot yet have dropped. This is a lower bound, with no
   claim that it is tight for the promised range.
2. **Let any computation on the seed choose a starting state.**
   For every $q$-state control there is one seed $1<x<2^{2q^2+2}$
   defeating all its starts simultaneously. Begin with $q^2$ odd
   readings. Consider the possible starting states in turn, following
   the same word so far from each. If a path to an alarm remains, append
   a shortest such path. Otherwise that start is already permanently
   silent. At most $q^2$ extra ticks are used, too few for any strict
   drop. Realize the resulting finite word. On that one seed each start
   has either signaled too soon or can never signal.

These are [promised_cost and defeat_advice](../SmallMachineUAlarm.lean).
They do not assume that the large inputs are random.

## 3. Checking a proof before running the orbit

There is a fair objection to the monitor. Being able to **recognize** a drop
does not by itself show that one will ever occur. The second comparison
asks for an inductive certificate with no waiting period. It gives us a
way to prove that the alarm eventually sounds.

A checker reads two finite strings together, a name $c$ and a candidate
integer $y$ written low bit first. The integer has no leading zero at the
high end. Padding is distinct from a data bit. Let $S_c$ be the set of
integers the checker accepts with that name. We require three properties.

1. Each $S_c$ is finite.
2. If $y\in S_c$ then $U(y)\in S_c$ with the **same** name.
3. Every positive $x$ belongs to some $S_c$ at time zero.

The name may depend arbitrarily on $x$. There is no algorithm or size
bound imposed on finding it. Once a name has been chosen, the entire
future orbit is in one finite set. A state must repeat.

### Why finite control fails

Suppose a $q$-state finite checker works. Among accepted names for $x$,
choose a shortest. Its length is at most $w(x)+q-1$. Otherwise a loop
on the part after the input ends could be deleted. Conversely every
member of that set has width at most the name length plus $q-1$.
Otherwise repeating a loop on the integer track would produce members of
arbitrarily large width, violating finiteness. The canonical top one is
preserved when the loop is repeated.

Hence no orbit covered this way can ever gain more than $2q-2$ bits.
The Mersenne gains are unbounded. This rules out **all** possible choices
of sets in this model. [Lean checks the two pumping arguments](../SmallMachineUEnvelopeLower.lean)
and [the subset construction](../SmallMachineUEnvelopeNFA.lean) which
extends impossibility to nondeterministic finite checkers.

Even if a name is first supplied at tick $t$ on the $n$-bit Mersenne
orbit, we must have $n+2\le t+2q$. Sampling every fixed $r>0$ ticks also
fails to remove the obstruction. Choose width $n=rm$ for arbitrarily
large $m$. The full peak then occurs on a sampled tick.

### A checker with eleven control states and one counter

Use $j$ identical marks as a name. The [accepted set](../SmallMachineUEnvelope.lean)
has two ways to qualify. Wire zero is the least significant bit.

* All lit wires have odd indices and $w(y)\le j$.
* Some wire $p$ in the word passes the guard below, all wires
  $p+1,p+3,\ldots$ are dark, and $w(y)+p+1\le j$.

The guard at zero always passes. At a positive wire it passes if that
wire is lit, or if the wire below is dark and the guard two wires down
passes (use zero when this goes below zero). This is a finite-memory
scan. The [one-turn checker](../SmallMachineUEnvelopeRun.lean) can guess
the marker, check the alternating wires above it, and count through
the marker once. After the binary input ends, each unused name mark
pays off one unit, with zero staying zero. Acceptance requires a final
zero. The counter is never read by a branch choice. The 11 states are
a sufficient construction, with no minimality claim.

**Coverage and closure.** Choose $j=2w(x)$ and the top lit wire as
marker. Each tick moves a positive marker down one position while
width increases by at most one. The [guard and clear lemmas](../SmallMachineUFront.lean)
preserve the bit tests. At marker zero, only even positions can be
lit. The next tick gives the odd-position case. From that case a
halving loses one digit and returns to the even-position case with
marker zero. In all cases the same $j$ works. The width never exceeds
$j$, which proves finiteness. For 31, use ten marks. At tick five
the value 642 has exactly wires 9, 7 and 1 lit, so it qualifies by
the first rule without any spare mark.

### Why a repeat reaches 1

The [independent cycle lemma](../SmallMachineUPeriodic.lean) handles
the part left open by confinement. Move around a hypothetical cycle
until the moving marker reaches zero. Only even wires can now be lit.
From there every second tick is even, so each pair preserves or
decreases width. A strict decrease cannot occur on a cycle, since
two whole periods return to the same state. Thus every pair begins
with an odd input. The [packed-bit identity](../SmallMachineUSparse.lean)
forces successively higher even wires to be zero. In a finite word this
leaves exactly 1.

The [convergence proof](../SmallMachineUFromEnvelope.lean) combines
these two steps. The parity counter's eventual success uses this proof.
The build excludes `SmallMachineUConvergence.lean` and reuses the earlier
local bit identities. There is no assumption that the counter will
eventually report a drop.

## Scope and prior work

A finite device given an extra signal saying whether the current width
is below the original one has an easy job. That comparison already
contains the information the first monitor has to recover. Grouping a
fixed number of successive observations into blocks retains every
parity. A finite monitor working at block boundaries would give a
finite monitor at the original clock by buffering one block. The
impossibility therefore survives this change, although exact state
counts need not. For the second test, delaying entry for a whole
input width changes the problem, as discussed in
[the earlier cutoff analysis](induction-cutoff.md).

Both tests permit arbitrary reasoning to establish the checker's
properties. They restrict what the checker can see or store. They
leave open other ranking functions, recursive induction, and proofs
on other encodings. In particular, no bound on general mathematical
proof length follows. The ordinary shortcut Collatz map lacks the
exact odd-tick width law used here.

* The [length bound of Khoussainov, Nies, Rubin and Stephan, Proposition 3.1](https://www.cs.auckland.ac.nz/~nies/papers_till_09/KhoussainovNiesEA_AutomaticStructuresRichnessLimitationsJOURNAL.pdf#page=5)
  is the standard finite-fiber pumping principle behind the second lower bound.
* [Ibarra and McQuillan, p. 4](https://arxiv.org/pdf/2212.01301#page=4)
  define reversal-bounded counters. Only the set checker is restricted
  to one reversal. The parity monitor can change direction many times.
* [Esparza, Raskin and Welzel-Mohr](https://arxiv.org/abs/2205.03060)
  study inductive invariants in regular model checking. Our explicit
  requirement of finite forward-closed sets is narrower.
* [Hewitt et al.](https://aclanthology.org/2020.emnlp-main.156/)
  study bounded-depth bracket languages and memory requirements.
  Reading odd as opening and even as closing gives the same running
  balance. Our question allows arbitrarily delayed answers and
  requires success only on a specified collection of actual orbits.

These are related techniques. No claim of priority is made.

## Reproduce

Run `python3 -B SmallMachineUProgressAudit.py` from the repository root
with Lean 4.29.0. It rebuilds 23 modules from source in a fresh directory,
checks the axiom lists for 35 declarations and runs six concrete tests.
The two main statements are `SmallMachineU.separation` and
`SmallMachineU.Envelope.separation`. The exact cost statements are
`budget_iff` and `exact_width_cost`. The additional lower bounds are
`Monitor.promised_cost`, `Monitor.defeat_advice`, `EnvelopeLower.delayed_cost`,
`EnvelopeLower.sampled_cost` and `EnvelopeLower.NFA.impossible`.
