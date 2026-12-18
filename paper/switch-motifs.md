# Why a fixed list of repeated parity patterns cannot cover the widths

We use the [two-tick graph and approach problem](switch-approach.md).
Write $k=5+10j$, $Q=2^k$ and $A=(3Q-19)/11$. The question here is
whether one can generate the **input parities** of a path from 0 to
$A$ by repeating a few fixed words. The control bits are separate.
This is a paper proof. It uses the Lean-checked window bound in the
linked note.

## Statement

Fix binary words $U_0,\ldots,U_d$ and nonempty binary words
$P_1,\ldots,P_d$. Allow the parity word

$$U_0 P_1^{m_1} U_1 P_2^{m_2} U_2\cdots P_d^{m_d} U_d$$

with **arbitrary** nonnegative repetition counts. The words and their
order are fixed once and for all. A finite menu of such expressions is
also allowed. In formal language terminology, these are examples of
bounded languages.

**Theorem.** The set of indices $j$ at which any word on this menu
can take the low residue from 0 to $A$ has upper natural density zero.
In other words, among $0\le j<J$ the fraction of successful indices
tends to zero as $J$ increases.

Even an unrestricted calculation of the repetition counts and controls
cannot make these expressions work on an entire arithmetic progression
of indices. The theorem permits infinitely many exceptional widths.
It leaves open recursive constructions with a growing number of blocks
or varying block contents. It also leaves open whether a fixed list of
repeated **control** words could produce sufficiently varied parities.

## A necessary condition at every intermediate row

Let $T$ halve an even input and send an odd input $x$ to $(3x+1)/2$.
This makes sense on rationals with odd denominators by using the parity
of the numerator. Their residues modulo powers of two use the inverse
of the denominator.

The target $A$ is the residue of $-19/11$ modulo $Q$. Given any fixed
parity suffix ending at the target, start at this rational endpoint
and work backwards through the suffix. At a tick with prescribed
parity $p$ the inverse is

$$B_p(y)=\frac{2y-p}{3^p}.$$

Its parity is indeed $p$. Every rational row is negative, and has
reduced form $-N/D$ with $D=11\cdot3^e$. The factor 11 persists
because the new numerator before reduction is $2N+pD$, nonzero
modulo 11. These rational rows depend only on the suffix.

Each actual low row must agree with its rational row modulo $Q$.
To see this, double the step equation. The control and the reduction
modulo $Q$ change the doubled equation only by multiples of $Q$.
The slope $3^p$ is invertible modulo $Q$, so agreement propagates
backwards. At **odd times**, the intermediate rows of the pairs,
the outgoing step has no control. The doubled equation then holds
modulo $2Q$. The actual intermediate row agrees with its rational
row modulo $2Q$ because agreement modulo $Q$ at the output suffices
after doubling. As the actual row lies in $[0,Q)$, bit $k$ of the
rational row must be zero.

For a fixed intermediate row $-N/D$ define $h_j$ as the representative
in $[0,D)$ of $N(2Q)^{-1}$ modulo $D$. Then $h_j\ne0$ and, once $Q>N$,
the representative of $-N/D$ modulo $2Q$ is

$$\frac{2Qh_j-N}{D}.$$

It lies below $Q$ exactly when $h_j<D/2$, since $D$ is odd and $N<Q$.
This is a necessary test. Ignoring the first-tick guard here only enlarges
the set of possible successes.

## Each new denominator cuts the possible indices

For $e\ge1$ the test on $h_j$ depends only on $j\bmod 3^{e-1}$.
Indeed, going from $j$ to $j+1$ multiplies $Q$ by $1024$. This
multiplier is 1 modulo 11 and has order $3^{e-1}$ modulo $3^e$.
For the latter claim, $1024-1=3\cdot341$ has exactly one factor of 3,
and cubing a number $1+3^s b$ with $s\ge1$ and $3\nmid b$ increases
the exponent of 3 in its difference from 1 by exactly one.

Suppose a new intermediate row has exponent $e'>e\ge1$. Inside
any one class of $j$ modulo $3^{e-1}$ there are $L=3^{e'-e}$ classes
modulo $3^{e'-1}$. Their values for the **new** row's $h_j$ are
distinct, by the order calculation and the fact that its reduced
numerator is prime to 3. All are congruent modulo $11\cdot3^e$.
They therefore form $L$ equally spaced points in
$[0,11\cdot3^{e'})$. At most $(L+1)/2$ lie in the lower half.
Thus at most a fraction $2/3$ of the smaller classes can survive,
regardless of which earlier classes survived. This argument uses
nested residue classes, with no independence assumption.

Consequently, a fixed suffix with $b$ intermediate rows whose positive
exponents strictly increase as we go backwards can occur on a set
of indices of upper density at most $(2/3)^{b-1}$. For each fixed
suffix the finitely many indices with $Q$ too small for the tests
do not affect this bound.

**Example.** For a suffix $(10)^4$, pulling the target back four pairs
gives $-2263/297$. The next row forward is $-1082/99$, at an
intermediate tick. For $j\ge1$, the three values of $h_j$ for indices
congruent to $0,1,2$ modulo 3 are $20,53,86$ respectively. Only the
first is below $99/2$. This single row excludes the suffix for two
of the three classes. Passing the test does not certify a path.

## Why repeating a terminal word gives such rows

We may stop a path at its first visit to $A$ at a **pair boundary**.
Every prefix of a word on the menu is still covered by a finite menu
of the same form. A cut inside a repetition leaves some complete copies
and a fixed prefix of one more copy. Also, we may make every repeated
word even in length by splitting its count into even and odd cases
and replacing it by its square. These changes allow the use of a
fixed phase within a repeated word.

Consider a suffix $P^m V$ with $P$ nonempty of even length $\ell$
and $V$ fixed. If $P$ consists entirely of zeros, all the odd ticks
in this suffix lie in $V$. For any fixed $M$ and $m\ge M$ take
$n=\lfloor(M\ell+|V|)/2\rfloor$ final pairs. At sufficiently large
widths $n\le(k-1)/2$, so the
[window theorem](../lean/SmallMachineWindowOdds.lean) gives
$n\le4|V|+5+2\cdot3^{|V|}$. Choosing $M$ large enough rules out this
case apart from finitely many indices.

Now let $P$ contain $u>0$ ones. Let $y$ be the rational obtained
by pulling the target $-19/11$ back through $V$. Pulling any value back
through $P$ is an affine function $F$ of slope $2^\ell/3^u$.
It has a unique rational fixed point $y_*$, with denominator prime
to 3 since that denominator divides $2^\ell-3^u$ up to sign.

If $y=y_*$, the forward orbit of $y$ is periodic and visits $-19/11$.
It must therefore be the four-cycle

$$-19/11\to-23/11\to-29/11\to-38/11\to-19/11.$$

Once the suffix spans at least four ticks, the row four ticks before
the end is already $A$ modulo $Q$. It is a pair boundary, contradicting
first arrival.

Otherwise, at the start of the $i$-th copy counting backwards,

$$F^i(y)=y_*+\frac{2^{i\ell}}{3^{iu}}(y-y_*).$$

Let $a$ be the exponent of 3 in $y-y_*$, counting denominator factors
negatively. For $iu>a$ the exponent of 3 in the reduced denominator
of this row is exactly $iu-a$. Adding $y_*$ cannot cancel a factor of
3 in that denominator. If these starts occur at odd times, we have the
required intermediate rows. If they occur at even times, move forward
one tick in each copy. That reduces the denominator exponent by the
first parity bit of $P$ once the exponent is positive. In either case
we have a strictly increasing sequence of positive exponents after
discarding a fixed number of initial copies counted from the end.

For every fixed $M$, any path with $m\ge M$ must pass the tests for
the fixed suffix $P^M V$. The number of usable rows tends to infinity
with $M$. The upper density of indices supporting such a first arrival
therefore tends to zero as $M$ increases.

## Finishing the proof

Induct on the number of repeated words. Without repetitions the
length is fixed, whereas the mandatory all-even prefix from 0 has
at least $(k-1)/2$ pairs by
[the prefix lemma](../lean/SmallMachineApproach.lean), and $A$ is odd.
For the induction step split the final repetition count at $M$.
The finitely many counts below $M$ each leave one fewer repeated word
and have upper density zero by induction. All larger counts share the
fixed suffix just analyzed. Their upper density tends to zero with
$M$. This proves the theorem, including finite unions.

**Corollary.** A deterministic finite-state transducer reading the
width or its index in unary, emitting a fixed finite parity string
per transition and optionally a final string per state, cannot
generate successful parity words on a positive-density set of indices.
On unary input its state sequence is eventually periodic. For each
possible stopping phase the output is a fixed prefix, repetitions
of a fixed string and a fixed ending. These possibilities form a
finite menu. A rule with access to the full growing residue, to the
digits of the index in another representation, or to unbounded working
memory need not have this form.
