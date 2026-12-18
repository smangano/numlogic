# Which rational Collatz cycles become integer cycles under a carry switch?

15 December 2026

**There is a finite test for every given cycle.** It finds all successful
switch positions, including any early exceptions, and the integer seed at
each one. The main idea is to stack all members of the proposed cycle in
rows. The requirement that each row maps to the next forces the bits of
the entire next column. The decisive event is reaching a column of zeros
with every carry cleared.

See the [prior-art review](switch-prior-art.md) for Stérin and Woods's
earlier zero-cut test, the general decidability argument and the
comparison with polynomial cycles.

For the cycle through $73/47$ the exact answer is $k=9+23j$ for
$j=0,1,2,\ldots$. The four other possible period-seven patterns never
work. The cycle through $13/35$ has three different progressions. There
are [successful cycles of unbounded period](switch-family.md), even at
the single position $k=5$.

## What counts as a conversion?

Use shortcut Collatz $T$, with $x/2$ on even inputs and $(3x+1)/2$
on odd inputs. A rational with odd denominator has the parity of its
numerator. Record the parities in time order as a word $w$ with $p$
letters and $s$ ones. Use the shortest repeating word and identify
cyclic rotations. A **lift** at $k$ is a positive integer cycle of the
[switched machine](five-state-switch.md) $H_k$ with this same parity
word. Its least period must then be $p$.

Count an ordinary positive integer cycle as a lift when the switch
leaves every step unchanged. This convention includes $1,2$. Every
lift of a nonintegral rational cycle necessarily uses a changed step.
We take the rational cycle or its word as given. Deciding if an
arbitrary input ever becomes periodic is a different question.

Index ticks from zero. Put

$$
D_0=2^p-3^s,\quad B_i=2^i3^{\sum_{j>i}w_j},\quad
A=\sum_{i:w_i=1}B_i .
$$

Composing the prescribed affine branches gives the unique rational
starting point $y_0=A/D_0$. Rotating the word gives the other points.
This correspondence is classical. See [Lagarias, Theorem 2.1](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf#page=3)
and the [historical notes](five-state-prior-art.md).

Two quick checks discard many words. Every even tick loses a bit and
an odd tick gains at most one. Every odd output is strictly larger than
$3x/2$. Counting width changes and multiplying the ratios around a
positive cycle therefore give

$$p\le 2s,\qquad 3^s<2^p.$$

[Lean checks both inequalities](../lean/SmallMachineLiftWidth.lean).
These exclude all negative cycles, zero, and even some positive cycles
such as the one through $1/5$ with word 100. The word 1100 through
$5/7$ passes both checks but fails the full test at every position.

## The forced columns

Write $b_i$ for the current bit of row $i$, and $c_i$ for its carry
into the next bit. Start at bit zero with $b_i=w_i$ and $c_i=2w_i$.
All row indices wrap around. At input bit $j\ge1$, row $i$ must emit
the current bit of row $i+1$ because the machine drops one bit.
The emission is the new input bit XOR the parity of the carry. Hence

$$b'_i=b_{i+1}\mathbin{\mathrm{XOR}}(c_i\bmod 2).$$

An even row always has zero carry. On an odd row a new zero lowers
the carry by one, stopping at zero. A new one sets it to 2, with
one exception. Below the switch, a one read in carry zero sets it
to 1. Call the update below the switch $F$ and the update from bit
$k$ onward $G$. Both operate on the whole column of bits and carries.

**Decision theorem.** Starting from the initial column $S$, follow
$F$ until a state repeats. For each state visited, including the
initial one, try following $G$ until either all bits and carries are
zero or a state repeats without reaching zero.

* A successful state at distance $d$ along the $F$ walk gives $k=d+1$.
* A success on the repeating part gives every $k$ obtained by adding
  a multiple of its period. A success before the loop gives an individual
  position.
* Infinitely many positions work exactly when the loop contains a success.

Indeed, all the column equations are forced. Finite integers have zero
tails and their carries clear after at most two more zeros. Conversely,
reaching the all-zero state gives finite rows satisfying every bit of
every step equation. Since zero maps to zero and the word contains a
one, all rows are positive. This also proves uniqueness at fixed $k$
and fixed starting phase.

There are at most $K=6^p$ states, or $2^p3^s$ using the even rows.
Thus an equivalent bounded test for infinitely many positions is

$$\exists d\in[K,2K),\quad \exists m\in[0,K),\qquad G^m F^d S=0.$$

The [column equivalence](../lean/SmallMachineColumns.lean) and
[bounded decision theorem](../lean/SmallMachineDecision.lean) are proved in
Lean. Stopping on the first repetition usually saves considerable work.
The worst-case bound is exponential in period.

## Seven ticks worked out

The five possibilities after the size checks are listed up to rotation.
The [individual decisions](../lean/SmallMachineShort.lean) are Lean theorems.

| Word | Rational start | Successful positions |
|---|---:|---|
| 1111000 | $65/47$ | none |
| 1110100 | $73/47$ | $9+23j$ |
| 1101100 | $85/47$ | none |
| 1011100 | $103/47$ | none |
| 1101010 | $101/47$ | none |

For 1110100 the ordinary walk repeats from $k=6$ with period 23.
Only $k=9$ succeeds in the first loop. Read each line of this table
across in time order. At column 8 we are about to change the rule.

| Bit just read | Bits in the seven rows | Carries into the next bit |
|---:|:---:|:---:|
| 0 | 1110100 | 2220200 |
| 8 | 1101000 | 1200100 |
| 9 | 0010101 | 0120200 |
| 10 | 0001010 | 0010100 |
| 11 | 0000000 | 0000000 |

For example, rotate 1101000 one step left to get 1010001. XOR with
the odd carries 1000100 to get 0010101. Reading the completed rows
as integers gives

$$263\to395\to593\to1402\to701\to1052\to526\to263.$$

Only the step from 593 changes. Its new output is $890+512$.

## From a successful column to a seed formula

Put $Q=2^k$. For each odd tick record a mask $M_i$ with bit $j-k$
set whenever a one is read at $j\ge k$ in carry zero. The
[carry identity](five-state-switch.md#where-the-rule-changes) gives
$H_k(x_i)=T(x_i)+QM_i$. Composing around the cycle gives

$$D_0 x_0=A+QZ,\qquad Z=2\sum_{i:w_i=1} B_i M_i.$$

The masks depend only on the switch state and its forced continuation.
Thus $Z$ stays fixed along each progression. Since $D_0$ is odd and
$Z$ is even, $x_0$ agrees with $y_0$ through bit $k$, inclusive.
Rotating proves the same for every row. This is the sense in which
the integer cycles approach the rational one as the switch moves up.

| Rational start | All successful $k$, with $j\ge0$ | Integer start |
|---|---|---|
| $73/47$ | $9+23j$ | $(73+24Q)/47$ |
| $13/35$ | $8+12j$ | $(13+1472Q)/35$ |
| $13/35$ | $12+12j$ | $(13+5692Q)/35$ |
| $13/35$ | $13+12j$ | $(13+2846Q)/35$ |

The three rows for 11110000 are the output of the finite test.
Lean additionally checks that the middle progression always works
and that **every** point on those cycles is at least $Q$. At $k=12$
the seed is 666127. Restricting the seed search to $[1,Q)$ would
miss this entire progression.

## Why the denominator predicts the stride

There is a second [arithmetic proof in Lean](../lean/SmallMachineLift.lean).
Write the positive rational points as $A_i/D$ with common odd
denominator $D$. Once $Q>\max_i(3A_i+D)$, write

$$D x_i=A_i+Q H_i,\qquad H_i=D h_i+u_i,\qquad 0\le u_i<D.$$

Here the $H_i$ are nonnegative integer coefficients. Congruence follows
from the preceding calculation, and $A_i<Q$ rules out a negative
coefficient. Then $h_i$ is the high part of $x_i$ and the incoming
odd carry is $\lfloor 3u_i/D\rfloor$. Indeed the exact expression
inside the floor has the additional term $(3A_i+D)/(DQ)<1/D$,
too small to cross an integer.

A lift exists exactly when a cyclic vector of these coefficients
satisfies $D\mid A_0+QH_0$ and

$$
2H_{i+1}=
\begin{cases}
H_i & w_i=0,\\
3H_i+2D M(\lfloor 3u_i/D\rfloor,h_i) & w_i=1.
\end{cases}
$$

Here $M(c,h)$ scans the high part from carry $c$ using $G$'s rule.
Subtracting the rational step gives the equations. Conversely, start
at the indicated integer and apply the step equations successively.
They preserve the representation and the prescribed parities and
close the cycle.

Only the divisibility check uses $Q$. Thus beyond the threshold the
answer depends only on $2^k\bmod D$. The eventual period divides the
multiplicative order of 2 modulo $D$ (use period 1 for $D=1$). A
certificate at any one exponent $0\le r<D$ gives infinitely many
positions by repeating that residue above the threshold. The column
test avoids an unbounded search over coefficient vectors.

## Extent of the phenomenon

The census counts shortest words up to rotation that pass the two
size checks. The recurring column includes $1\leftrightarrow2$.

| Period | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | Total |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Eligible | 1 | 1 | 2 | 3 | 5 | 15 | 14 | 45 | 42 | 141 | 231 | 457 | 762 | 1719 |
| Recurring | 1 | 0 | 0 | 0 | 1 | 7 | 0 | 0 | 4 | 4 | 0 | 65 | 19 | 101 |

Every word that worked once in this range worked infinitely often.
Whether this holds in general remains open here. Of the
15 candidates at period eight, seven of the eight with four odd ticks
succeed and none of the seven with five odd ticks do.

Three further results have paper proofs and executable examples.

* [Width above the switch](switch-width.md) bounds the high bits
  independently of $k$. The bound is sharp for the example at $k=12$.
* [Two paths through five low bits](switch-family.md) construct
  exponentially many patterns along a sequence of periods. The key
  identity is $z^s+(1+z)^s=1$ over the two-element field when $s$ is
  a power of two. It closes the high bits for any allowed concatenation
  of that length in pairs. Every resulting cycle occurs at $k=5$ and
  at infinitely many higher positions.
* [Counting and classifying the two paths](switch-itineraries.md)
  gives 147,158 distinct cycles of least period 128 in this family
  alone. At $k=5$ even an infinite concatenation produced by a finite
  integer must be periodic from the start or after one tick.

These results concern the switched machines. A positive integer cycle
for ordinary Collatz would require every correction to vanish.

## Reproduction

Run from the repository root with Python 3 and the pinned Lean version.

~~~sh
python3 -B claude/machines/switch_cycles.py --rational 73/47 --limit 7 --full
python3 -B claude/machines/switch_cycles.py --word 11110000 --full
python3 -B claude/machines/switch_cycles.py --census 15
python3 -B claude/machines/audit_switch.py
~~~

The [classifier](../claude/machines/switch_cycles.py) uses the width
bound by default. The option `--full` also checks by state repetition and
replays the first seed of each reported progression. The limit on a
rational input bounds the search for its return, leaving the switch
position unrestricted.

The [audit](../claude/machines/audit_switch.py) rebuilds the Lean
modules, checks 37 axiom reports, regenerates the
[short certificates](../claude/machines/switch_certificates.py),
and compares both algorithms on all 269 eligible words through period
12. It independently searches the possible high parts through period 7
for $1\le k\le12$. The census and completeness of the lists of words
are computational results. The [certificate checker](../lean/SmallMachineCert.lean)
proves the individual short exclusions without trusting the generator.
