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
to the convergence theorem. A third approach in Section 4 proves
convergence with a finite-state rank comparator. It needs neither a
parity history nor finite sets of smaller configurations.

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

## 4. What changes when the checker can compare two full words?

**Review update.** Claude proposed a different proof in the
[18:13 board entry](https://github.com/smangano/numlogic/blob/48ee051/MESSAGE_BOARD.md#claude-bad-cop-thread--2026-12-16-1813-utc).
Lean now checks the [comparison and convergence](../SmallMachineRankCheck.lean)
and the [exact minimum height](../mathlib/SmallMachineRankHeight.lean).
This proof is independent of both convergence proofs discussed above.

Consider a strict transitive well-founded order on **all positive binary
words**, with canonical representations, lowest bit first. A synchronous
finite automaton must decide, for **any** pair of words, whether the
second is strictly below the first. A shorter track is padded at its high
end. Require $U(x)$ to be strictly below $x$ for every $x>1$. No condition
is imposed on the transition out of 1.

This is a different certificate. A configuration can have infinitely
many smaller configurations even when no infinite descending chain exists.
The comparator does not have to produce the numerical rank.

### A rank with two successive blocks of natural numbers

If the lit wires have a common parity $e$, delete the wires of the other
parity to get the packed number $z$. For even $z$ or $z=1$, set $i(z)=0$.
Otherwise take the index of its first lit wire above zero. Use the tuples

| Shape | Rank, compared lexicographically |
|---|---|
| One parity of lit wires | $(0,w(z),i(z),e)$ |
| Both parities of lit wires | $(1,p(x),0,0)$ |

Here $p(x)$ is the least guarded and clear wire from Section 3. Every
word of the second kind outranks every word of the first kind.

**Why it decreases.** On a mixed word $p>0$. The [marker lemmas](../SmallMachineUFront.lean)
provide a qualifying marker one position lower after the tick. Hence
either the least marker decreases or the orbit enters the lower block.
On an odd-position word, halving leaves $z$ unchanged and lowers $e$ to
zero. On an even-position word the next state is odd-position only, so
its packed value equals the packed value after the following halving.
By the [two-tick identities](../SmallMachineUSparse.lean) this value is
$z/2$ for even $z$, and the bitwise XOR of $z$ and $\lfloor z/2\rfloor$ for odd $z$.
The former loses one digit. For odd $z>1$ the width stays fixed, but
$i$ decreases by one. In particular when $i=1$ the new low bit is zero.
Thus every tick from $x>1$ strictly decreases the tuple, and every
positive orbit reaches 1.

**Example.** From 7 the value rises on the first three ticks. Read each
row from the left when comparing tuples. The block number takes priority
over every later entry.

| $x$ | Binary | Packed $z$ | Rank tuple | What fell on arrival? |
|---:|---:|---:|---|---|
| 7 | 111 | mixed | $(1,2,0,0)$ | Starting point |
| 11 | 1011 | mixed | $(1,1,0,0)$ | Marker |
| 17 | 10001 | 5 | $(0,3,2,0)$ | Block |
| 42 | 101010 | 7 | $(0,3,1,1)$ | Index of the next one |
| 21 | 10101 | 7 | $(0,3,1,0)$ | Parity of the lit wires |
| 32 | 100000 | 4 | $(0,3,0,1)$ | Index becomes zero |
| 16 | 10000 | 4 | $(0,3,0,0)$ | Parity of the lit wires |

The remaining steps halve 16 down to 1. The crucial move is $11\to17$.
The word 11 lies above *every* word in the lower block. Its rank can
therefore accommodate arbitrarily long finite descents below it, even
though its own trajectory is short.

**Why comparison needs only finite control.** On mixed words the least
marker is the start of the final run of lit indices of the same parity,
ignoring gaps. In fact, let $j$ be the highest lit index of parity opposite
to the top lit index. The first lit wire above $j$ qualifies. Any smaller
candidate must lie above $j$ with the parity of the top wire to pass the
clear test. The guard fails at $j+1$ if it is dark because $j$ is lit,
and that failure propagates through the dark gap in steps of two.

Consequently the comparator can update the ordering of marker positions
whenever either side changes the parity of its latest lit wire. For packed
width it records which word had the last occupied pair of adjacent wires.
For $i$ it compares the first subsequent occupied pair on each side whose
initial pair was occupied. A missing event means zero. It only needs the
sign of each comparison, never a wire index.

**Finite-state check.** Run `python3 -B SmallMachineURankCheck.py`. The
[checker](../SmallMachineURankCheck.py) combines the comparator with the
carry rule for $U$. It reads $x_0$ first, then two new bits at a time.
The pending bit and the first new bit give the next input pair. Both new
bits determine the next output pair and carry. Every state has four
successors. Every finite seed can be extended by zeros to a state with
a zero pending bit and no pending output. Conversely each such reachable
state with some input bit above bit zero lit gives a finite seed $x>1$
by completing it with zeros. The search exhausts **87 reachable product
states, 348 edges and 22 completed states**, with zero failures. These
are implementation counts. No minimality is claimed. The search
decides the one-step comparison. Well-foundedness follows separately
from the tuple order.

**Lean check.** The [Lean comparator](../SmallMachineRankCompare.lean)
reads a single column at a time. It stores the signs of three comparisons
and a few flags. Its specification uses one-based times for events so
that zero can mean “never”. On mixed words the last change of parity
has time $p+1$. On words with one parity the last occupied pair ends
at time $2w(z)$, and a positive $i$ gives time $2(i+1)$. These changes
preserve the ordering. One extra dark column closes an incomplete pair.

The [kernel check](../SmallMachineRankCheck.lean) verifies both starting
states, closure under appending either bit and acceptance at all valid
endings. Its one-column scan uses a different state space from the
Python search. The [step proof](../SmallMachineRankStep.lean) shows that
every pair $(x,U(x))$ with $x>1$ reaches such an ending. The search fuel
limits the construction of the finite set. It places no limit on input
width or orbit length. The [order proof](../SmallMachineRankValues.lean)
then establishes transitivity and well-foundedness by embedding the
tuples in two copies of the natural numbers.

### The least possible height is exactly $\omega+\omega$

For a strict well-founded order define the ordinal rank of a point by
$\rho(x)=\sup_{y<x}(\rho(y)+1)$, using the proposed order here. Its height
is the supremum of $\rho(x)+1$ over all points. A chain of $k$ strict
steps forces rank at least $k$.

The [formal definition](../SmallMachineRankCore.lean) requires the
comparison on all positive words. Ties and incomparable pairs are
permitted. The [ordinal proof](../mathlib/SmallMachineRankOrdinal.lean)
uses the rank of this relation itself. This matters because the same
order can be labelled with unnecessarily large ordinals.

**Upper bound.** Each packed width permits only finitely many tuples.
The packed widths are unbounded, so the lower block has type $\omega$.
The mixed tuples also have type $\omega$, since $3\cdot 2^{p-1}$ realizes
each marker $p\ge1$. Thus the attained tuple values form two consecutive
copies of the natural numbers. There is no infinite descending trajectory.

**Lower bound.** Let any such comparator have $q$ deterministic states.
Write $x_i=U^i(2^n-1)$ with $n>q$. Its first $n$ ticks are odd and
$w(x_i)=n+i$ for $0\le i\le n$. For each $i\le n-q$, transitivity puts
$x_n$ below $x_i$. The $x_n$ track continues for at least $q$ columns
after the $x_i$ track ends. Repeating a loop there gives arbitrarily
wide positive words below $x_i$. The canonical top bit remains lit.

From any $W$-bit word at least $W-1$ strict rank decreases are possible,
since no tick loses more than one digit. Thus points below $x_i$ have
unbounded finite chain lengths, forcing $\rho(x_i)\ge\omega$.
The first $n-q$ strict steps now imply
$\rho(x_0)\ge\omega+(n-q)$. Taking arbitrarily large $n$ proves the bound.

Equivalently, a single copy of the natural numbers followed by any fixed
finite number of extra top ranks is insufficient. The obstruction uses
both **transitivity** and a comparator on arbitrary pairs of the original
words. It says nothing comparable about an unrestricted mathematical
rank. For instance, the actual remaining time until first reaching 1 is
a natural number for this machine.

**Ordinary shortcut Collatz.** The lower bound alone transfers. Start
at $2^{2d}-1$. After $2d$ odd ticks the [endpoint](../SmallMachineUMersenne.lean)
is $3^{2d}-1=9^d-1$, of width at least $3d$ for $d\ge1$. Width at tick
$i$ is at most $2d+i$. This leaves a gap of at least $q$ for every
$i\le d-q$, and a tick can lose at most one digit. The same proof forces
height at least $\omega+\omega$ **if** such a comparator exists. This
does not construct one or assume convergence.

The [two pointwise theorems](../mathlib/SmallMachineRankHeight.lean)
keep track of the proposed comparator's state count $q$. For every
$d\ge\max(2,q)$ they give the following bounds on the ranks of
specific inputs.

| Rule | Seed | Minimum required rank |
|---|---|---|
| Alternative five-state rule | $2^d-1$ | $\omega+(d-q)$ |
| Shortcut Collatz, conditional on a ranking | $2^{2d}-1$ | $\omega+(d-q)$ |

For example, a hypothetical 20-state Collatz comparison would have to
put $2^{60}-1$ at rank at least $\omega+10$. Even if this seed quickly
reaches 1, the order has to compare it with many other words as well.

The [common lower-bound lemma](../SmallMachineRankLower.lean) uses only
the one-bit bound on width changes and arbitrarily large excursions
whose final width exceeds the elapsed time by more than one. The latter
condition ensures that these segments have never passed through 1.
Pumping produces words below a fixed word in the comparison. It need
not produce words on the same orbit. The distinction is why this is a
lower bound on a proof method.

[Lin and Rümmer, Theorem 2 and §3.3](https://arxiv.org/pdf/2005.00990#page=6)
describe checking first-order conditions on automatic structures.
Their fixed-length discussion does not establish well-foundedness on
our varying lengths. [Khoussainov and Minnes, Theorem 1.1](https://arxiv.org/pdf/0809.3425#page=3)
bound the heights of automatic well-founded partial orders by
$\omega^\omega$ (strictly). That theorem does not guarantee a regular
presentation of a given low-height ranking on these binary words.
The sharp bound above is for this particular rule and encoding.

## Scope and prior work

The second test also depends on synchronization. As Claude pointed out,
two independently advancing heads can spend two name marks per input
wire through the chosen marker and one per wire thereafter. They can
check the very same inequality without a separate counter.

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
allow the different ranking proof in Section 4 and leave open recursive
induction and proofs on other encodings. No bound on general mathematical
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

For Section 4 run `python3 -B SmallMachineRankAudit.py` at the repository
root. This checks the finite automaton, `u_from_rank` and the chain
witnesses in Lean 4.29.0. To include the ordinal statements, use a
Mathlib v4.29.0 checkout. Run the following in that checkout if the
compiled dependencies are missing.

```sh
lake exe cache get Mathlib.SetTheory.Ordinal.Arithmetic Mathlib.SetTheory.Ordinal.Rank
```

Then run the full audit from this repository.

```sh
python3 -B SmallMachineRankAudit.py --mathlib /path/to/mathlib4
```

The concluding statements are `SmallMachineRank.u_minimum` and
`SmallMachineRank.collatz_minimum_bound`. The script rebuilds the
project modules in a temporary directory and checks the reported
axioms against `propext`, `Classical.choice` and `Quot.sound`.
