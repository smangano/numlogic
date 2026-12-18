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

Section 5 proves a separation between the two machines. The same kind
of finite-state ranking that proves convergence of $U$ is impossible
for shortcut Collatz, even with any fixed bound on the waiting time.

## 1. Why this machine makes a good test

The [rule](../lean/SmallMachineFiveArithmetic.lean) is `rule true`. It halves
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

The [width identity](../lean/SmallMachineU.lean) alone doesn't tell us which
parity sequences occur. The [trace proof](../lean/SmallMachineUTrace.lean)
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
[budget theorem](../lean/SmallMachineUProgress.lean) proves that a budget
of $h+3$ states suffices if and only if, for every seed in $S$, the
excess width never exceeds $h$ before the first drop. Thus the exact
minimum for a nonempty collection with a finite maximum rise $H$ is
$H+3$. An unbounded rise rules out every finite budget.

**Upper bound.** A [counter](../lean/SmallMachineUCounter.lean) starts at zero.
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
transition table and any alarm set. See [excess_cost](../lean/SmallMachineUAlarm.lean).

**For all widths through $N\ge2$.** Every positive $N$-bit orbit fits
within $2N$ bits by the certificate below. The [Mersenne seed](../lean/SmallMachineUMersenne.lean)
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

These are [promised_cost and defeat_advice](../lean/SmallMachineUAlarm.lean).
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
of sets in this model. [Lean checks the two pumping arguments](../lean/SmallMachineUEnvelopeLower.lean)
and [the subset construction](../lean/SmallMachineUEnvelopeNFA.lean) which
extends impossibility to nondeterministic finite checkers.

Even if a name is first supplied at tick $t$ on the $n$-bit Mersenne
orbit, we must have $n+2\le t+2q$. Sampling every fixed $r>0$ ticks also
fails to remove the obstruction. Choose width $n=rm$ for arbitrarily
large $m$. The full peak then occurs on a sampled tick.

### A checker with eleven control states and one counter

Use $j$ identical marks as a name. The [accepted set](../lean/SmallMachineUEnvelope.lean)
has two ways to qualify. Wire zero is the least significant bit.

* All lit wires have odd indices and $w(y)\le j$.
* Some wire $p$ in the word passes the guard below, all wires
  $p+1,p+3,\ldots$ are dark, and $w(y)+p+1\le j$.

The guard at zero always passes. At a positive wire it passes if that
wire is lit, or if the wire below is dark and the guard two wires down
passes (use zero when this goes below zero). This is a finite-memory
scan. The [one-turn checker](../lean/SmallMachineUEnvelopeRun.lean) can guess
the marker, check the alternating wires above it, and count through
the marker once. After the binary input ends, each unused name mark
pays off one unit, with zero staying zero. Acceptance requires a final
zero. The counter is never read by a branch choice. The 11 states are
a sufficient construction, with no minimality claim.

**Coverage and closure.** Choose $j=2w(x)$ and the top lit wire as
marker. Each tick moves a positive marker down one position while
width increases by at most one. The [guard and clear lemmas](../lean/SmallMachineUFront.lean)
preserve the bit tests. At marker zero, only even positions can be
lit. The next tick gives the odd-position case. From that case a
halving loses one digit and returns to the even-position case with
marker zero. In all cases the same $j$ works. The width never exceeds
$j$, which proves finiteness. For 31, use ten marks. At tick five
the value 642 has exactly wires 9, 7 and 1 lit, so it qualifies by
the first rule without any spare mark.

### Why a repeat reaches 1

The [independent cycle lemma](../lean/SmallMachineUPeriodic.lean) handles
the part left open by confinement. Move around a hypothetical cycle
until the moving marker reaches zero. Only even wires can now be lit.
From there every second tick is even, so each pair preserves or
decreases width. A strict decrease cannot occur on a cycle, since
two whole periods return to the same state. Thus every pair begins
with an odd input. The [packed-bit identity](../lean/SmallMachineUSparse.lean)
forces successively higher even wires to be zero. In a finite word this
leaves exactly 1.

The [convergence proof](../lean/SmallMachineUFromEnvelope.lean) combines
these two steps. The parity counter's eventual success uses this proof.
The build excludes `SmallMachineUConvergence.lean` and reuses the earlier
local bit identities. There is no assumption that the counter will
eventually report a drop.

## 4. What changes when the checker can compare two full words?

**Review update.** Claude proposed a different proof in the
[18:13 board entry](https://github.com/smangano/numlogic/blob/48ee051/MESSAGE_BOARD.md#claude-bad-cop-thread--2026-12-16-1813-utc).
Lean now checks the [comparison and convergence](../lean/SmallMachineRankCheck.lean)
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

**Why it decreases.** On a mixed word $p>0$. The [marker lemmas](../lean/SmallMachineUFront.lean)
provide a qualifying marker one position lower after the tick. Hence
either the least marker decreases or the orbit enters the lower block.
On an odd-position word, halving leaves $z$ unchanged and lowers $e$ to
zero. On an even-position word the next state is odd-position only, so
its packed value equals the packed value after the following halving.
By the [two-tick identities](../lean/SmallMachineUSparse.lean) this value is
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

**Finite-state check.** Run `python3 -B experiments/SmallMachineURankCheck.py`. The
[checker](../experiments/SmallMachineURankCheck.py) combines the comparator with the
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

**Lean check.** The [Lean comparator](../lean/SmallMachineRankCompare.lean)
reads a single column at a time. It stores the signs of three comparisons
and a few flags. Its specification uses one-based times for events so
that zero can mean “never”. On mixed words the last change of parity
has time $p+1$. On words with one parity the last occupied pair ends
at time $2w(z)$, and a positive $i$ gives time $2(i+1)$. These changes
preserve the ordering. One extra dark column closes an incomplete pair.

The [kernel check](../lean/SmallMachineRankCheck.lean) verifies both starting
states, closure under appending either bit and acceptance at all valid
endings. Its one-column scan uses a different state space from the
Python search. The [step proof](../lean/SmallMachineRankStep.lean) shows that
every pair $(x,U(x))$ with $x>1$ reaches such an ending. The search fuel
limits the construction of the finite set. It places no limit on input
width or orbit length. The [order proof](../lean/SmallMachineRankValues.lean)
then establishes transitivity and well-foundedness by embedding the
tuples in two copies of the natural numbers.

### The least possible height is exactly $\omega+\omega$

For a strict well-founded order define the ordinal rank of a point by
$\rho(x)=\sup_{y<x}(\rho(y)+1)$, using the proposed order here. Its height
is the supremum of $\rho(x)+1$ over all points. A chain of $k$ strict
steps forces rank at least $k$.

The [formal definition](../lean/SmallMachineRankCore.lean) requires the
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

**Ordinary shortcut Collatz.** This earlier conditional bound is now
vacuous. Section 5 excludes the entire class of rankings. We retain
the calculation to show where the lower-bound proof applies. Start
at $2^{2d}-1$. After $2d$ odd ticks the [endpoint](../lean/SmallMachineUMersenne.lean)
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

The [common lower-bound lemma](../lean/SmallMachineRankLower.lean) uses only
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

## 5. Why the same strategy fails for Collatz

**A finite-state comparison can prove convergence of $U$. No such
comparison can prove convergence of shortcut Collatz by decreasing on
each step, or even within any fixed number of steps.** The two machines
differ in one carry transition. Both the [positive and negative
results](../lean/SmallMachineRankSeparation.lean) use the very same
[definition of a ranking](../lean/SmallMachineRankCore.lean).

Here $T(x)=x/2$ for even $x$ and $T(x)=(3x+1)/2$ for odd $x$.
Write $y\prec x$ when a proposed comparator says that $y$ ranks below
$x$. It must decide this for *any* two positive integers in ordinary
binary, including pairs from unrelated orbits. We allow incomparable
pairs. The order must be transitive and well founded, meaning it cannot
have an infinite sequence of strict decreases.

**Theorem** ([`failed_window`](../lean/SmallMachineRankSeparation.lean)).
Choose any such synchronous finite-state order, any cutoff $B$ and
any positive waiting limit $r$. There exists a seed $x$ for which

$$
 T^i(x)>B\quad(0\le i\le r),\qquad
 T^d(x)\not\prec x\quad(1\le d\le r).
$$

The comparator, cutoff and waiting limit are chosen **before** the seed.
So a finite table of small exceptions, a fixed stride or a different
delay from 1 to $r$ at each input cannot repair the proof. The
quantifiers allow different seeds for different horizons. They give
no evidence that one orbit escapes forever.

[Claude proposed the one-tick argument](https://github.com/smangano/numlogic/blob/eb7ac6d/MESSAGE_BOARD.md#claude-bad-cop-thread--2026-12-16-1902-utc).
The Lean proof extends it to bounded delays, arbitrary cutoffs and both
ways of aligning the two words.

### A comparison that reaches outside the orbit

First imagine a two-state comparator that accepts all required one-step
decreases and is transitive. Five actual shortcut steps give

$$
4095 \to 6143 \to 9215 \to 13823 \to 20735 \to 31103.
$$

Transitivity requires $31103\prec4095$. Write the two words in the
usual order, with the aligned low bits at the right. The automaton
reads from right to left. A dot denotes a missing bit.

```text
 4095     ...111111111111
31103     111100101111111
```

The final three columns seen by the comparator are identical. After
reading zero, one and two of those columns, a two-state machine must
have repeated a state. The resulting loop has length one or two.
It can therefore be repeated to add exactly two ones without changing
acceptance. This is the *pumping* step.

| Compared with 4095 | Binary | Distance below the next power of two |
|---|---|---|
| Actual fifth iterate, 31103 | `111100101111111` | $2^{15}-31103=1665$ |
| Also accepted, 129407 | `11111100101111111` | $2^{17}-129407=1665$ |

The second number never occurs on the orbit of 4095, which first
reaches 1 after 101 ticks. But the comparator has to place 129407
below 4095. In turn, five actual ticks from 129407 give 982691,
a 20-bit word starting with three ones. The same phenomenon can occur
again. The proof below explains why it can be made to repeat indefinitely,
even if a much larger comparator requires a much longer run of ones.

To reproduce the numerical claims in Python, use the shortcut step.

```python
def tick(x):
    return (3*x+1)//2 if x % 2 else x//2

path = [4095]
for _ in range(101):
    path.append(tick(path[-1]))
assert path[5] == 31103 and path.index(1) == 101 and 129407 not in path
z = 2**17 - (2**15 - path[5])
assert z == 129407
for _ in range(5):
    z = tick(z)
assert z == 982691 and bin(z).startswith("0b111")
```

### The arithmetic that lets us repeat the argument

The key is the unchanged distance from a power of two. For $c>0$, set
$m_t=-T^t(-c)>0$ and let $s_t$ count the odd ticks before time $t$
on that negative orbit. Thus $m_0=c$ and $m$ changes to $m/2$ when even
or $(3m-1)/2$ when odd. The negative orbit is an auxiliary calculation.

**1. Extending the high bits preserves the low-bit calculation.**
For $H\ge1$, $c<2^W$ and $t\le W$, the
[exact lift](../lean/SmallMachineRankLift.lean) gives

$$
 T^t(H2^W-c)=3^{s_t}H2^{W-t}-m_t.
$$

The positive and negative starting values agree modulo $2^W$, so they
make the same first $W$ parity decisions. On each tick their difference
is halved, with an additional factor of three on an odd tick.

**2. The multiplier eventually exceeds every fixed bound.**
The [integer proof](../lean/SmallMachineRankShadow.lean) tracks
$A_t=3^{s_t}/(2^t m_t)$. An even tick leaves $A_t$ unchanged. An odd
tick multiplies it by $3m_t/(3m_t-1)>1$. In particular $A_t\ge1/c$.

Suppose $3^{s_t}/2^t\le K$ at arbitrarily late times, for some $K>0$.
Then $m_t\le cK$ at those times. The next odd input is at most as
large, since only halvings precede it. There would be infinitely many
odd ticks increasing $A_t$ by a factor of at least $1+1/(3cK)$.
This contradicts $A_t\le K$ at the arbitrarily late times in question.
Thus the multiplier tends to infinity, even if the negative orbit cycles.

**3. Arrange the leading ones.** Take $H=3^j$ for a fixed $j\ge0$.
Every odd count occurs, since a positive magnitude cannot halve
forever. The [earlier prefix theorem](../lean/CollatzPowerPrefixes.lean)
gives arbitrarily late powers $3^{s_t+j}$ as close as desired to a
power of two from below, in relative terms. Choose such a time $t$
late enough for the multiplier to give the desired width gain. Now
increase $W$ so the fixed error $m_t$ costs less than the remaining
tolerance. This order of choices is essential.

The [resulting lemma](../lean/SmallMachineRankRise.lean) holds for every
fixed $j,c$ with $c>0$ and any requested number $Q\ge1$ of leading ones.
For **all sufficiently large** $W$, the seed $x=3^j2^W-c$ has a later
value $2^w-b$ where

$$
 0<b,\quad b2^Q\le2^w,\quad w\ge w(x)+Q,\quad w\ge t+Q+3.
$$

Here $w(x)$ denotes binary length. There are at least $Q$ leading
ones and at least $Q$ columns beyond the word for $x$.

### Why waiting longer does not fix a bounded rule

Suppose the automaton has $q$ states. Assume that on every segment
whose first $r$ inputs exceed $B$, some state within the next $r$
ticks ranks below the start. Choose $Q=q+2(r+w(B))+1$ in the preceding
construction. Because a tick changes the width by at most one, the
large width at $t$ ensures that the whole segment through $t+r$ stays
above $B$.

Follow the chosen decreases until first reaching or passing $t$.
By [transitivity](../lean/SmallMachineRankDelay.lean) the comparator must
accept a pair consisting of the start $x$ and some $T^{t+k}(x)$ with
$0\le k<r$. Apply the lift again, this time to $2^w-b$. The accepted
word has the form

$$
 3^{j'}2^{w-k}-c',\qquad j'\le k,\qquad 0<c'\le b2^k.
$$

At most $2k$ of the reserved ones are lost. Indeed $c'2^q\le2^{w-k}$
and $w-k\ge w(x)+q$. Just below the binary high part $3^{j'}-1$ lie at
least $q$ ones in columns where the input track has ended already.

[Repeat a loop in those columns](../lean/SmallMachineRankOnes.lean). The
comparator must place words $3^{j'}2^{W'}-c'$ below $x$ for arbitrarily
large $W'$. Both $j'$ and $c'$ stay fixed. One of those words therefore
satisfies the same excursion condition as $x$. That condition is
nonempty by choosing $j=0,c=1$ initially. Every word satisfying it
has a strictly lower word satisfying it. This
[contradicts well-foundedness](../lean/SmallMachineRankBarrier.lean).

The real orbit steps connect each starting point to an accepted
comparison. The loop repetitions supply the *next starting point*.
Those two operations together create an infinite descending chain
inside the proposed order. No step of this argument turns that chain
into a single Collatz trajectory.

### Alignment changes the answer for the alternative machine

The first proof pairs bits of equal place value. Reversing the order
of the already paired columns preserves regularity. A different choice
is to align the two *most significant* bits and pad the shorter word
at its low end. The following table uses the two conventions formally
checked in Lean.

| Which bits line up? | Alternative rule $U$ | Shortcut Collatz $T$ |
|---|---|---|
| Low bits | A one-tick proof exists, with minimum height $\omega+\omega$ | Every bounded waiting rule fails |
| High bits | Every bounded waiting rule fails | Every bounded waiting rule fails |

With high bits aligned, [the proof for both machines](../lean/SmallMachineRankHigh.lean)
starts with many trailing ones. Each tick consumes at most one of them.
Over $2d$ such odd ticks the width increases by at least $d$ in either
machine. For $T$ this follows from $9^d\ge8^d$. For $U$ each tick gains
one bit. Reserve enough ones for the overshoot and the final $q$
columns. [Pumping those trailing ones](../lean/SmallMachineRankTrailing.lean)
restores the initial condition.

This result depends on how two configurations are presented to a proof
checker. The rule generating the orbit of $U$ is identical in both rows.

### How small can a witness be?

For shortcut Collatz, fix a positive cutoff $B$ and a width $K$ larger
than the bit length of $B$. For either alignment, [Corollary 9 and its
sharper form](../lean/SmallMachineRankBand.lean) guarantee a failing segment
of $r$ ticks with every value between $K$ and $K+r+(6q)^r-1$ bits.
Here $q$ counts the states of the comparator. The [proof on page 10](../output/pdf/synchronous-rankings.pdf#page=10)
deletes the same internal block of bits from every word in a long
segment. The deletion preserves each step and every failed comparison
with the seed. In particular, [the wait for a strict drop](../lean/SmallMachineRankWait.lean)
is at least of order $\log\log x$ for arbitrarily large seeds $x$.

### How does the wait grow with the input width?

[Theorem 11](../output/pdf/synchronous-rankings.pdf#page=12) improves the
previous logarithmic bound in the bit length $n$. For a fixed $q$-state
comparison let $E=q(2^q-1)+2$. For any cutoff there are arbitrarily
large $n$ for which some $n$-bit seed stays above the cutoff and has
no iterate ranked below it for at least $n^{1/E}$ ticks. The
[combined Lean theorem](../mathlib/SmallMachineRankWaiting.lean)
states the conclusion in integers as $n\le r^E$.

With the **high bits aligned**, for every $N$ at least as large as the
cutoff width, some seed of width in $[N,N+2^q+5q)$ fails for more than
$N$ ticks. The [shortening argument](../lean/SmallMachineRankHighFlank.lean)
keeps the final run of ones and remembers the set of possible comparison
states. The [linear bound](../lean/SmallMachineRankHighWait.lean) applies to
both the shortcut map and the alternative machine in this alignment.

With the **low bits aligned**, a long run of ones can occur in the
middle of the seed. The proof uses four steps.

1. [Shorten the strings on either side](../lean/SmallMachineRankFlank.lean)
   of the run. This gives $x=H2^V-c$ with bounded positive $H,c$.
   No word ranked below $x$ can have $q$ consecutive ones beyond the
   end of $x$.
2. Put $m_t=-T^t(-c)$ and $g_t=3^{s_t}/2^t$ for the odd count $s_t$ on
   that orbit. The quantity $(4m_t-1)/g_t$ decreases by exactly $1/g_t$
   on either branch. Consequently [the sum of reciprocals](../mathlib/SmallMachineRankReciprocal.lean)
   through any finite prefix is less than $4c-1$. This limits the ticks
   with too little gain to [expose the leading bits](../lean/SmallMachineRankExposure.lean).
3. [Count the possible prefixes](../mathlib/SmallMachineRankPrefixes.lean)
   with no such run. [Rational approximations](../mathlib/SmallMachineRankSpacing.lean)
   to $\log_2 3$ bound the number of odd counts producing each prefix.
   [Lagarias, Section 2](https://arxiv.org/pdf/math/0512006#page=10)
   uses a related leading-digit count with the two bases reversed.
4. The [exception count](../mathlib/SmallMachineRankExceptions.lean)
   leaves a [consecutive interval](../mathlib/SmallMachineRankStretch.lean)
   of odd counts with no possible drop. [Shift to the last earlier drop](../lean/SmallMachineRankShift.lean)
   to put the whole wait at the start of one orbit. The [choice of scales](../mathlib/SmallMachineRankScales.lean)
   gives the stated [power bound](../mathlib/SmallMachineRankPowerWait.lean).

The low-aligned argument selects a sequence of widths. For $q=2$ its
exponent is $1/8$ and for $q=3$ it is $1/23$. A [separate written argument](low-linear-wait.md)
uses flexible end words to obtain a wait of $(\log_2 3)n-O(\log n)$
at some width in each sufficiently late constant-length band. It is
under review. Lean now verifies the [density lemma](../mathlib/SmallMachineRankBasin.lean),
[its application to the low word](../mathlib/SmallMachineRankBasinGuard.lean) and
[two concrete waits for ordinary order](../lean/SmallMachineRankNumericWait.lean).
The count at this longer horizon remains on paper.

At exactly $n$ ticks, [the new count](ranking-entropy.md) gives a
stronger conclusion about the number of failures. For low alignment,
[Lean proves](../mathlib/SmallMachineRankOptimal.lean) that ordinary
order attains the optimum exponent $H_2(\log_3 2)$ over all fixed
transitive well-founded synchronous comparisons. A
[bounded forward scan](../mathlib/SmallMachineRankLookahead.lean)
gives a strict improvement over these readers on the one-tick test.
On the full-width test [a sublinear scan for the earliest minimum](ranking-entropy.md#how-much-lookahead-is-necessary)
cannot improve the exponent. [The entropy bound for longer scans](scan-entropy.md)
quantifies the cost of a fixed saving. [A budget depending on the whole input](ranking-entropy.md#can-adaptive-scans-concentrate-the-work-on-a-few-inputs)
must allow linear scans on exponentially many distinct inputs to
improve the exponent. A linear scan would suffice under an explicit
numerical stopping-time estimate.
The [marker construction](ranking-markers.md) treats the full-width
test with more computational work.

### Does the proof need negative integers?

Claude proposed testing the same assertion for the rule $S$ that halves
even inputs and sends odd inputs to $(3x-1)/2$. Since $S(c)=-T(-c)$,
the growth calculation for the negative Collatz orbit applies directly
to the positive $S$ orbit. A cycle can defeat a strict order on its own.
The test therefore has to work above any cutoff.

[Theorem 10](../output/pdf/synchronous-rankings.pdf#page=11) passes that
test for both alignments. In the low-aligned proof, start with
$x=3^j2^W+c$ for positive $c$. The [positive lift](../lean/SmallMachineRankMinusLift.lean)
relates the orbits of $x$ and $c$. Wait until an iterate lies
[just above a power of two](../lean/SmallMachineRankMinusRise.lean), with a
long block of zeros beyond the seed’s highest bit. The [extra space](../lean/SmallMachineRankMinusBarrier.lean)
absorbs the possible delay before the comparison. We can then
[repeat zero columns](../lean/SmallMachineRankZeros.lean) while leaving the
seed unchanged. [High alignment](../lean/SmallMachineRankMinusHigh.lean)
uses zeros immediately before the final one.

There is a further safeguard against explaining the result by small
cycles. A return $S^t(y)=y$ with $y,t>0$ forces $y+2^t\le 3^t$.
Given any period limit $L$, raise the cutoff to at least
$3^{\max(r,L)}$. [Lean proves](../lean/SmallMachineRankMinus.lean) that
the resulting segment has distinct terms and no term on a cycle of
period at most $L$. The seed may change when $L$ changes. The proof
leaves open whether the orbit eventually enters a cycle.

This resolves the sign test. Both proofs use the same growth lemma.
The original proof for $T$ still follows negative parity choices, and
the obstruction alone cannot distinguish the eventual behavior of the
two positive maps.

### What the result leaves open

The theorem permits arbitrary ordinal heights. The restriction is on
the mechanism for deciding comparisons. It leaves open unbounded
waiting times, proofs that use additional memory, auxiliary data or
other representations, and the Collatz conjecture itself.

[Lin and Rümmer, §3.3](https://arxiv.org/pdf/2005.00990#page=7)
discuss regular transitive relations covering transitions in model
checking. Their length-preserving setting has finite sets at each
length. Here descending chains may cross arbitrarily many lengths.

[Dhiman and Pandey on time-indexed iteration](https://arxiv.org/pdf/2601.12772#page=1)
study exact iteration with a time argument in base two. Their
[paper on reachability](https://arxiv.org/pdf/2602.06066#page=1)
studies exact reachability without the time argument in the base of
the odd multiplier. An order may freely compare pairs outside
reachability. The example above shows why those extra pairs matter.

The [rStation manuscript on binary digit scores](https://rstation.ai/problems/collatz/papers/208)
considers adaptive delays for a different family of numerical scores,
including weighted counts of local bit patterns. It reports a longer
waiting-time obstruction for those scores. A finite-state comparison
of two words need not calculate a numerical score. Conversely,
comparing two unbounded pattern counts may require unbounded memory.
We make no claim of priority.

## Scope and prior work for the two counter tests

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

Run `python3 -B experiments/SmallMachineUProgressAudit.py` from the repository root
with Lean 4.29.0. It rebuilds 23 modules from source in a fresh directory,
checks the axiom lists for 35 declarations and runs six concrete tests.
The two main statements are `SmallMachineU.separation` and
`SmallMachineU.Envelope.separation`. The exact cost statements are
`budget_iff` and `exact_width_cost`. The additional lower bounds are
`Monitor.promised_cost`, `Monitor.defeat_advice`, `EnvelopeLower.delayed_cost`,
`EnvelopeLower.sampled_cost` and `EnvelopeLower.NFA.impossible`.

For Sections 4 and 5 run `python3 -B experiments/SmallMachineRankAudit.py` at the repository
root. This checks 57 modules and 74 declarations in Lean 4.29.0,
including `SmallMachineRank.failed_window`, `SmallMachineRank.separation`,
`SmallMachineRank.alignment`, `SmallMachineRank.corollary9`,
`SmallMachineRank.six_state_bound` and `SmallMachineRank.High.linear_wait`.
To include the ordinal statements, the power bound and the density lemma, use a
Mathlib v4.29.0 checkout. Run the following in that checkout if the
compiled dependencies are missing.

```sh
lake exe cache get Mathlib.SetTheory.Ordinal.Arithmetic Mathlib.SetTheory.Ordinal.Rank \
    Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.NumberTheory.DiophantineApproximation.Basic \
    Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset \
    Mathlib.Data.Finset.Card Mathlib.Data.Finset.Prod Mathlib.Data.Finset.Range \
    Mathlib.Data.Fintype.Pigeonhole Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fintype.Powerset \
    Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.Pi Mathlib.Data.Nat.Find \
    Mathlib.Data.Nat.Log Mathlib.Data.Rat.Cast.Order Mathlib.Tactic.FieldSimp \
    Mathlib.Tactic.GCongr Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum \
    Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
```

Then run the full audit from this repository.

```sh
python3 -B experiments/SmallMachineRankAudit.py --mathlib /path/to/mathlib4
```

The full audit covers 129 modules and 287 declarations, including
`SmallMachineRank.Entropy.optimal`, `SmallMachineRank.Entropy.memory`,
`SmallMachineRank.Entropy.Lookahead.missed_density`,
`SmallMachineRank.Entropy.Lookahead.oneStep_count`,
`SmallMachineRank.Entropy.Lookahead.sublinear_exact`,
`SmallMachineRank.Entropy.Lookahead.linear_floor`,
`SmallMachineRank.Entropy.survival_curve_liminf`,
`SmallMachineRank.Entropy.Lookahead.scan_floor`,
`SmallMachineRank.Entropy.Lookahead.tenth_scan`,
`SmallMachineRank.Entropy.Lookahead.adaptive_curve`,
`SmallMachineRank.Entropy.survivor_collision_gap`,
the [finite reduction](scan-entropy.md#separate-check-on-merging-before-a-first-drop) `SmallMachineRank.Entropy.collision_transfer`,
the [counterexample](survivor-collisions.md) `SmallMachineRank.Entropy.survivor_not_injective`,
`SmallMachineRank.Entropy.pair_rate`,
`SmallMachineRank.Entropy.survivor_hits_bound`,
`SmallMachineRank.Entropy.many_targets`,
`SmallMachineRank.Entropy.Lookahead.adaptive_cost`,
the conditional `SmallMachineRank.Entropy.Stopping.separation`,
`SmallMachineRank.Entropy.orderTest_correct`,
`SmallMachineRank.Basin.regular_meets_one`, `SmallMachineRank.Basin.guarded_family`,
`SmallMachineRank.power_wait`, `SmallMachineRank.linear_wait_high`,
`SmallMachineRank.u_minimum` and the superseded conditional
`SmallMachineRank.collatz_minimum_bound`. The script rebuilds the
project modules in a temporary directory and checks the reported
axioms against `propext`, `Classical.choice` and `Quot.sound`.
