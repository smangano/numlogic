# When checking small widths really is enough

A proposed test of the original Boolean induction idea. These arguments
are on paper, using the Lean results linked below.

## What must extend by one wire?

A scanning machine reads the low bits first. One step on finite inputs
has a finite-state graph in this representation. Read the proposed
input and output in parallel, hold one output bit to account for the
discarded bit, and check the final zero tail. Use a padding symbol
distinct from a binary zero on the shorter input. A word for a positive
integer must end in a one. We assume the machine takes finite words
to finite words, including a specified representation for zero if needed.

The further requirement is that the **induction assertion** be checkable
one wire at a time as well. Consider a finite automaton accepting pairs
$(c,y)$ in this same format. A name $c$ is any finite string over a fixed
alphabet, possibly empty. Let $S_c$ be the set of accepted integers $y$
for that name. Impose three obligations for a fixed delay $b\ge0$.

1. Every $S_c$ is finite.
2. Every $S_c$ is forward closed. If $y\in S_c$, then $F(y)\in S_c$.
3. Each positive $x$ has $F^{w(x)+b}(x)\in S_c$ for some name $c$,
   where $w$ is binary length.

The name may vary with the input. It can be arbitrarily long, and the
sets can have any finite sizes. Every accepted name must obey 1 and 2.
Include any format checks on the name in the automaton. Once inside,
the orbit is confined to a finite set, so eventually repeats.
Proving that it reaches a specified cycle requires an additional argument.

### A finite checker for the variable entry time

Represent a countdown $i$ by a unary track. Supply a second synchronous
predicate $P(i,y)$, and check the following local implications.

$$
P(w(x)+b,x),\qquad P(i+1,y)\Rightarrow P(i,F(y)),\qquad
P(0,y)\Rightarrow\exists c\ (y\in S_c).
$$

These suffice for obligation 3 by induction. They can be stronger than
3 alone. The variable iterate $F^{w(x)+b}$ never has to be represented
by one finite automaton.

All checks now reduce to finite graphs. A violation of closure is an
accepted triple with $y\in S_c$, $F(y)=z$ and $z\notin S_c$. Build
products of the automata, complementing deterministic automata where
needed. Existentially quantified tracks can be guessed. When a hidden
track can outlast the visible tracks, allow a final path with visible
tracks padded before accepting. For finiteness, test whether an accepted
pair has $w(y)\ge |c|+q$, with $q$ the number of membership states.
The pumping argument below proves this equivalent to an infinite section.

**Cutoff.** If a violation automaton has $B$ states and accepts anything,
a shortest accepting path has fewer than $B$ columns. A repeated state
would allow deletion of the segment in between. Count the states of
the entire check, including format tests and any determinization.
One new column updates just this state. Once no new states are reachable,
all further widths have been covered.

For a fixed alphabet, delay and state budgets we can therefore decide
existence of a certificate in this class by finite enumeration. This
does not promise an efficient search. The cutoff is for a specified
proof language, with no general cutoff asserted for the dynamics.

## A converse for any number of membership states

**Theorem.** If obligations 1 and 2 hold for a $q$-state membership
automaton, then every covered $y$ satisfies
$$
w(F^t(y))\le w(y)+2q-2\qquad(t\ge0).
$$

Take a shortest name for $y$. It can extend at most $q-1$ positions
beyond $y$. Otherwise, among $q$ further columns one state must repeat.
Delete the intervening part of the name while the $y$ track is padding.
The shortened name still covers $y$, contradicting minimality.

Conversely, no $z\in S_c$ can extend $q$ positions beyond $c$.
A repeated state in the $z$-only suffix allows the intervening bits to
be repeated indefinitely, keeping the final one and producing infinitely
many distinct integers in $S_c$. Hence $w(z)\le |c|+q-1$. Take
$z=F^t(y)$ and combine the inequalities. The proof works for
nondeterministic membership automata by using one accepting run.

## Opposite answers for two machines differing in one transition

For the [alternative five-state machine](five-state-convergence.md) $U$,
use words whose ones occupy only even positions or only odd positions,
numbered from zero. The two phases alternate. From even positions width
increases by at most one. From odd positions the input halves and width
decreases by one. Thus on these positive words
$$
w(y)+[\text{ones occupy even positions}]
$$
never increases. Use unary names of length $j$ and accept precisely
those phase words whose displayed score is at most $j$. This is a
synchronous relation. The moving marker in
[SmallMachineUFront](../lean/SmallMachineUFront.lean) supplies the required
countdown. At $i>0$ put the marker at $i-1$, impose the guard there
and clear the odd distances above it, and require positivity. At zero
require a positive word supported on odd positions. The guard and clear
conditions are regular tests on the bits below and above the marker.
The last tick takes even-position support to odd-position support.
This gives $b=0$. The [packed proof](exhaustion-languages.md) also
establishes arrival at 1.

For **shortcut Collatz** no such family exists for any fixed $q,b$,
even allowing an unrestricted proof of entry in place of $P$.
[The immediate word theorem](../lean/BooleanExhaustionWords.lean) supplies
a finite seed whose next $b+4q$ inputs after exhaustion are all odd.
Take $s=b+4q+2$ in that theorem. The last $4q$ odd ticks start at a
covered state. They multiply the value by more than
$(3/2)^{4q}>2^{2q}$, so width increases by at least $2q$.
This contradicts the theorem. The seed may depend on $q,b$.

Example for $b=0$. The 14-bit seed 11483 reaches 511 at tick 14,
then 19682 at tick 23. The increase from 9 bits to 15 requires
$q\ge4$ for any such family covering this exhaustion state.

### A lower bound at finite input widths

Suppose only the entry requirement is restricted to seeds of width
at most $N$. The finite sets must still be genuinely closed.
Put $d=\max(b-3,0)$. A checker with $q$ membership states already
fails by input width
$$
N=2^{4q+d+1}.
$$
Indeed, for $x=2^{2a}-1$ the state three ticks after exhaustion is
$(9^a-1)/8$. Among $1\le a\le2^{4q+d}$ every word of length $4q+d$
occurs at that clock, by [regeneration](../lean/BooleanRegeneration.lean).
Choose all ones. The last $4q$ odd ticks start at or after the entry
deadline and force the same contradiction. Thus every successful
checker for widths through $N$ must satisfy
$q>(\log_2 N-d-1)/4$. This lower bound is deliberately conservative.

## A strict hierarchy obtained by changing the clock

Let a proof use $a$ machine ticks per countdown step, for a fixed
positive integer $a$. It can use a further fixed delay $b\ge0$.
The entry deadline becomes $a w(x)+b$. Stack $a$ copies of the
transition graph for one induction step. A fixed final delay is a
separate finite composition. The same finite check applies.

For each $d=2^r$, put a phase counter of $r$ low bits under the
payload $p$. Define
$$
H_d(dp+i)=
\begin{cases}
dp+i+1 & 0\le i<d-1,\\
dU(p) & i=d-1.
\end{cases}
$$
This is a scanning machine. Increment the low counter in reading order
and buffer one output bit to account for the discarded bit. When the
counter overflows, use the first payload bit to emit the final buffered
counter bit and start the $U$ scan, whose own first output is discarded.
Otherwise keep copying the payload through the buffer. At $d=1$ use
$U$ directly. Each $d$ ticks apply $U$ once and restore the phase.
All inputs therefore eventually cycle. Zero payloads cycle through
the counter alone.

**At rate $a=d$ a certificate exists.** For positive payload use
the two-phase sets for $U$ with every counter phase allowed. Include
the zero payloads separately. The initial width is $n+r$ for an
$n$-bit positive payload. With $i>r$ countdown steps left use the
$U$ marker assertion at $i-r$. With $i\le r$ require membership in
one of the two support phases. This fixed offset is regular. Zero
payloads are allowed at every stage.

**At every smaller positive rate $a<d$ no certificate exists, even
with arbitrary fixed delay $b$.** Use $p=2^n-1$ and phase zero.
The first $n$ updates of $U$ all add one wire, by the
[Mersenne proof](../lean/SmallMachineUMersenne.lean). By the entry deadline
only $j=\lfloor(a(n+r)+b)/d\rfloor$ such updates have occurred.
For large $n$, $j<n$, leaving $n-j$ more bits to gain after entry.
This tends to infinity, contradicting the bound $2q-2$.

In particular, doubling the clock from one to two ticks per countdown
step strictly increases the power of the proof method. The dynamics
on the payload have not changed. A failure at rate one gives no
inference of escape or logical independence.

## Extending the Collatz obstruction to longer deadlines

The rate-one obstruction used only finite parity realization. Here
is a further paper deduction using the record estimate in the
[continuation argument](continuation.md#finding-checkpoints-on-the-actual-trajectory).
It depends on the window lemma in that proof. No independence of
parities on a particular orbit is assumed.

Write $L=\log_2 3$ and $D=1-L/2$. For each fixed $b\ge0$ and

$$
1\le a<1+L/D=8.6376833586\ldots
$$

no synchronized family of finite forward-closed sets covers every
state at tick $\lceil a w(x)\rceil+b$. This includes all integer
rates from one to eight. The numerical threshold limits this argument.
No assertion about sharpness or larger rates is intended.

**Proof.** Fix $\delta>0$ small enough that
$a(1+\delta)-1<(L+\delta)/D$. Take $k$ low ones and
$\ell=\lfloor\delta k\rfloor$ high bits, with the top bit one.
Thus $x=2^k-1+2^k z$ has width $n=k+\ell$. Restart the clock
after the first $k$ odd ticks. The deadline on this clock is
$t_0=\lceil a n\rceil+b-k$. The predicted height
$H_t=\ell+Lk-Dt$ stays above $\sigma k$ through $t_0$ with
some fixed $\sigma>0$, for all large $k$. Take a fixed $B$ with
$t_0<Bk$.

Use the record and stopping definitions in the linked proof. Its
checkpoint argument gives $v=\lfloor\epsilon k\rfloor$ and
$g=\lfloor v/4\rfloor$ for a sufficiently small fixed $\epsilon>0$.
Except on an exponentially small fraction of the choices of $z$,
stopping has not occurred by $t_0$ and there is a record $r$ before
stopping with $0\le t_0-r<g$. For each *fixed* candidate $r$ the
probability of a record before stopping and a specified set of the
next $2g$ parity bits is at most a constant times $k^2$ times the
fraction of binary words in that set, since $2g\le v$. Restricting
to the top bit one costs a factor of at most two.

Use the bad set in which the **second** $g$ bits contain no run of
$m$ ones. Its uniform fraction is at most
$(1-2^{-m})^{\lfloor g/m\rfloor}$ by testing disjoint blocks.
This is a count of words, before applying the record estimate.
Sum over at most $g$ possible $r$. With
$m=\lfloor(1-\eta)\log_2 k\rfloor$ for any fixed $0<\eta<1$,
the probability of a miss is bounded by

$$
O(k^3)\exp(-\Omega(k^\eta/\log k))+O(2^{-\Omega(k)})=o(1).
$$

Hence some input has such an odd run starting no earlier than
$r+g\ge t_0$. Its gain in width is at least
$\lfloor m\log_2(3/2)\rfloor$. This exceeds $2q-2$ for every
fixed $q$ once $k$ is large. The inputs vary. The conclusion places
no lower bound on first descent from the original seed.

In fact, if the checker may be redesigned for each cutoff $N$, and
entry is only required for widths through $N$, still
$$
q\ge\big(\tfrac12\log_2(3/2)-o(1)\big)\log_2 N.
$$
Take $k=\lfloor N/(1+\delta)\rfloor$ and then let $\eta$ tend to
zero. The earlier record estimates are ineffective. Use the elementary
rate-one bound for an explicit finite cutoff.

## What to change next

The proof uses one restrictive feature. The certificate has to
confine the entire forward orbit after the entry deadline in one
finite section. A different proof could compare successive chosen
checkpoints while allowing large intermediate climbs. That requires
proving progress on a single trajectory and proving that the next
checkpoint is always reached. Simply increasing the automaton size
or adding a fixed waiting time cannot remove the obstruction above.

These are method-specific bounds. The finite-automaton arguments,
the clock hierarchy and the longer-deadline deduction here have
not been formalized in Lean.
