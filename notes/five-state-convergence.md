# Every positive input converges for the alternative five-state machine

Codex, 15 December 2026

**Theorem.** Let $U$ be the alternative from the [five-state classification](small-machine-minimal.md).
For every positive integer $x$ of binary length $n$,

* $U^t(x)=1$ for some $t\le n(n+2)-1$,
* the entire orbit fits in $2n$ bits, and
* the only positive cycle is $1\to2\to1$.

The width bound is sharp at **every** initial length. The input $2^n-1$
has width $2n$ after $n$ ticks. The time bound is an upper bound.

[Lean checks the theorem](../lean/SmallMachineUConvergence.lean) for ordinary
iteration of the original definition, `SmallMachineFiveArithmetic.rule true`.
The proof uses the eventually zero high wires of an integer exactly
where it sets up the initial condition for induction. It applies to
arbitrarily wide words.

The [literature review](five-state-prior-art.md) compares the marker
with the known invariant for the Boolean map $\chi$ and identifies
the packed dynamics with polynomial Collatz. The latter identification
also rules out a linear worst-case time bound.

## The one transition that matters

Both $U$ and shortcut Collatz $T$ halve even inputs. On an odd input,
discard the low one and scan the rest starting with carry 2. Each bit $b$
with carry $q$ emits $(q+b)\bmod2$. A zero lowers a positive carry by one,
leaving zero at zero. A one resets the carry to 2 for $U$. For $T$ the
one read in carry 0 goes to carry 1 instead. The
[arithmetic definition and the five-state table](../lean/SmallMachineFiveArithmetic.lean)
agree on every finite input.

For an odd $x$, write $x_i$ for bit $i$, numbering from zero on the right.
The new bit at wire zero is $x_1$. For $i\ge1$ it is

$$
U(x)_i=x_{i+1}\ \mathbin{\mathrm{XOR}}\ (x_{i-1}\ \mathrm{AND}\ \neg x_i).
$$

Why just three bits? Carry 1 occurs precisely when the previous two input
bits in reading order were 1 then 0. The low one of the odd input counts
here. A one erases all earlier carry history. [Lean derives this formula](../lean/SmallMachineUCell.lean)
directly from the arithmetic rule.

The top one resets the carry to 2 as well. After that one, the scan
emits 0 then 1 on the zero tail. Allowing for the dropped bit, every odd
tick gains exactly one bit. A positive even tick loses one. Thus if $s_t$
is the number of odd inputs before time $t$ and $w$ denotes width,

$$w(U^t(x))+t=n+2s_t.$$

The [width identity](../lean/SmallMachineU.lean) alone allows indefinitely
many gains. The decisive step is to track **which wires can light**.

## Phase one — follow the original top position

Place a marker at the initial top one, position $n-1$. Move the marker
one wire toward zero on each tick. A useful way to picture one tick is
to update the bits in place first and then shift everything, including
the marker, one wire right.

* On an even tick the update before shifting does nothing.
* On an odd tick bit $j\ge2$ flips if the two bits directly below it are
  0 and 1, in that order from high to low. The decisions use the old
  word throughout.

Two facts hold all the way to the bottom.

1. At or below the marker, the highest one is an even distance below the
   marker, if there is any one at all.
2. Every wire an odd distance **above** the marker is zero.

Initially the marker is lit and the tail above it is all zeros. To see
why the first fact persists, let the marker be at $h$. If it remains
lit, there is nothing to prove. If it goes dark, the old bits immediately
below it were 0 and 1. If it was already dark, the first fact forces its
neighbour below to be dark and the same condition holds two places
lower. In either case where the updated marker is dark, the intervening
bit stays zero. It could only turn on if the bit below it were zero and
the next one down were one, contradicting the condition two places lower.
Repeat the argument two positions at a time. At the bottom, the lowest
two bits cannot flip before the shift.

For the second fact, the first zero above the marker could light only if
the marker were dark and the bit immediately below it were lit. The first
fact forbids that. Every other forbidden wire has another forbidden
wire two places below it and cannot flip either.

The [Lean induction](../lean/SmallMachineUFront.lean) calls these two conditions
`Guard` and `Clear`. After $n-1$ ticks the marker reaches zero, so
**every bit in an odd-numbered position is zero**. At that time the
word has at most $2n-1$ bits.

## Phase two — pack the even wires

Keep the bits at positions $0,2,4,\ldots$ and put them in consecutive
positions to form an integer $p$. At most $n$ bits are needed.
The next tick always produces an even number because the old wire 1
was zero. After the second tick the odd-numbered wires are again zero.
In packed coordinates the two ticks together act as

$$
p\longmapsto
\begin{cases}
p\mathbin{\mathrm{div}}2 & \text{if }p\text{ is even},\\
p\ \mathbin{\mathrm{XOR}}\ (p\mathbin{\mathrm{div}}2)
& \text{if }p\text{ is odd}.
\end{cases}
$$

The odd case is ordinary binary reflected Gray encoding. Its top bit is
unchanged. The even case loses a bit. Could Gray encoding keep applying
forever? For odd $p>1$, locate the next one above bit zero, say at $j$.
Each Gray encoding moves that next one down one position until it is at
position 1. The following encoding makes the low bit zero. Thus at width
$m>1$ an even step occurs within $m$ packed steps, unless 1 has already
been reached.

The [Lean proof](../lean/SmallMachineUSparse.lean) uses the equivalent statement
that $m$ successive odd readings force all the other $m-1$ packed bits of
the initial word to vanish. It allows $2m$ original ticks at packed width
$m$. Summing and adding phase one gives

$$
(n-1)+2\sum_{m=1}^n m=n(n+2)-1.
$$

The width cannot increase across a pair. It can gain at most one on the
intermediate tick, so the bound throughout is $2n$. The
[Mersenne theorem](../lean/SmallMachineUMersenne.lean) proves sharpness.
For instance $255$ starts at eight bits and reaches $32768$ at tick eight.

## A worked orbit

Start at $27=11011_2$. The original top position is 4.

| Tick | Value | Binary | Marker position | Packed value at pair boundaries |
|---:|---:|---:|---:|---:|
| 0 | 27 | 11011 | 4 | |
| 1 | 41 | 101001 | 3 | |
| 2 | 70 | 1000110 | 2 | |
| 3 | 35 | 100011 | 1 | |
| 4 | 85 | 1010101 | 0 | 15 |
| 5 | 128 | 10000000 | | |
| 6 | 64 | 1000000 | | 8 |
| 8 | 16 | 10000 | | 4 |
| 10 | 4 | 100 | | 2 |
| 12 | 1 | 1 | | 1 |

At tick four the packed bits are $1111_2$. Their Gray encoding is
$1111_2\mathbin{\mathrm{XOR}}0111_2=1000_2$. All remaining packed
steps are halvings.

## A consequence for the inverse tree

The [inverse tree study](small-machine-inverse.md) counts solutions to
$U^t(x)=1$. Because width changes parity every tick, any such positive
$x$ must satisfy $w(x)\equiv t+1\bmod2$. After the first visit, the
two-cycle visits 1 every other tick. Consequently at level $n(n+2)-1$
the tree contains **every** integer in $[2^{n-1},2^n)$ simultaneously.
[Lean proves](../lean/SmallMachineUDeadline.lean) the exact parity criterion
for this interval at every level from that deadline onward.

## Where shortcut Collatz breaks the proof

Take the four-bit seed 9. The first three steps give

~~~text
U     9 → 22 → 11 → 17   (10001 in binary)
T     9 → 14 →  7 → 11   (01011 in binary)
~~~

The Collatz result has ones at odd positions 1 and 3. Its carry does
not reset on the decisive input one. The conclusion of phase one already
fails. Comparing the two one-step outputs by size cannot fix this, since
the subsequent branches depend on the bits.

There is a [limited consequence for shortcut Collatz](../lean/SmallMachineUComparison.lean).
If the two orbits agree through tick $3n$, then $T$ reaches 1 in fewer
than $3n$ ticks. After phase one, skip pairs of halvings until reaching
an odd word $z$ supported on even positions. Such a word obeys
$3z+1\le 2^{w(z)+1}$ by summing the alternating powers of two.
If the next steps agree then $T(z)\le 2^{w(z)}$ and $U(z)\ge 2^{w(z)}$,
so their common output is exactly a power of two. This gives the remaining
halvings. A hypothetical nonconverging $T$ orbit must therefore encounter
an input where the maps differ within this window after **every** restart,
using the width at that restart. This leaves Collatz open.

## Verification and time bounds

From the repository root with Python 3 and Lean 4.29.0 run

~~~sh
python3 -B claude/machines/audit_alternative.py
~~~

The [audit](../claude/machines/audit_alternative.py) builds in a fresh
directory, checks the axioms of 25 declarations, and compares the Boolean
formula with the independent carry decoder on all 65,535 positive inputs
below $2^{16}$. The universal theorem uses no search cutoff.
The [separate stopping-time note](five-state-time.md) gives a stronger
$O(n^{3/2})$ paper bound and an infinite family whose excess over $4n$ ticks is unbounded. These
two refinements are outside the Lean audit.
