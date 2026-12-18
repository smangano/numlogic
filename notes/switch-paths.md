# A low-bit test for exponentially many cycles at one fixed switch

Research note, 15 December 2026. Paper proof with executable witnesses.

The [earlier construction](switch-family.md) gives unbounded periods for
$H_5$. Moving any one of those cycles to higher cutoffs gives a progression
that depends on its period. Can a single arbitrarily late cutoff support
exponentially many cycles along an unbounded sequence of periods?

The [reduction at residue zero](switch-zero.md) gives a different
sufficient condition that only requires a positive return. Lean checks
that reduction, the two-tick equations and the joining rule below.

**Partial answer.** A single finite return path suffices for each fixed
$k$. The [witnesses](../claude/machines/switch_paths.py) give such a path
for every $5\le k\le17$. For each of these machines and each power of
two $b\ge2$, there are at least

$$\frac{2^b-2^{b/2}}{64b}$$

distinct positive integer cycles of least period $64b$. The range of
switches is a finite check. The period parameter is unbounded.

## Finite test

Set $Q=2^k$, $k\ge 2$, and let $T$ be shortcut Collatz. Start with low
residue $L=1$. Each edge covers two ticks. Choose a bit $a$, disallowing
$a=0$ if $L$ is odd and $3L+1\ge2Q$. Form the least nonnegative residues

$$M=(T(L)+aQ/2)\bmod Q,\qquad N=T(M)\bmod Q.$$

Record $p=L\bmod2$, $q=M\bmod2$, give the edge weight $p+q-1$ and
move to $N$. The choice $a=0$ at 1 gives a loop $I$ of weight zero
with parity 10.

**Sufficient condition.** Find any walk $B$ from 1 back to 1 of
total weight zero whose parity word differs from repeating 10. Total
weight zero means equal numbers of odd and even ticks. The test is
sufficient only. Failure would leave other kinds of cycles possible.

At $k=6$ the bits 1101 give the following walk.

| $L$ | $a$ | $M$ | $N$ | $pq$ | Carry into the high part at the second tick |
|---:|---:|---:|---:|:---:|---:|
| 1 | 1 | 34 | 17 | 10 | 0 |
| 17 | 1 | 58 | 29 | 10 | 0 |
| 29 | 0 | 44 | 22 | 10 | 0 |
| 22 | 1 | 43 | 1 | 01 | 2 |

The last carry would fail the old restriction. With the correction
below this gives the integer cycle

$$5185\to8866\to4433\to10810\to5405\to8364\to4182\to2091\to5185.$$

## Why the extra carry works

At each pair entrance put the coefficients of a binary polynomial
$A(z)$ on the even positions of the high part $h=\lfloor x/Q\rfloor$.
At the intermediate tick use a polynomial $C$ on the odd positions.
The required bit $a$ is $A(0)$. These two support conditions give
exactly the low-bit transitions above, since the intermediate high
part is even.

For an odd tick with incoming carry $c$, let $b_j$ denote the bits of
$h$. The new bit 0 of the high part is

$$b_1\mathbin{\mathrm{XOR}}[c=2\text{ and }b_0=0].$$

Indeed reading $b_0=1$ resets the carry to 2, while reading zero
leaves carry 1 precisely when $c=2$. At every position $j\ge1$ the
[earlier formula](switch-family.md#closing-the-high-bits-exactly)
still gives $b_{j+1}+b_{j-1}$ over the two-element field. By then
two bits have been read, and adjacent ones are absent. Even ticks
just shift.

At the first tick the forbidden choice excludes the extra bit. At the
second tick the incoming high part has $b_0=0$, and an extra bit at
position 0 lies on an allowed wire. Write $\delta=[q=1\text{ and }3M+1\ge2Q]$.
The two equations are

$$zC=(1+pz)A+a,\qquad A'=(1+qz)C+\delta.$$

In particular, at pair $i$,

$$zA_{i+1}=R_i A_i+E_i,\qquad
R_i=(1+z)^{p_i+q_i},\qquad E_i=a_i(1+q_i z)+z\delta_i.$$

Only the additive term has changed. For any closed walk of weight
zero with $s$ pairs, the product of the $R_i$ is $(1+z)^s$. If $s$
is a power of two, $z^s+\prod R_i=1$. The finite polynomials

$$A_i=\sum_{j=0}^{s-1}z^j E_{i+j}\prod_{u=j+1}^{s-1}R_{i+u}$$

with cyclic indices solve all equations by cancellation. The constant
coefficient is $a_i$, so each intermediate division by $z$ works.
The resulting rows are finite integers. The initial residue 1 makes
the start positive, and zero cannot occur since it is fixed. This
uses the [known polynomial cancellation](switch-prior-art.md) with
the actual low residues and the modified carry term.

## Counting and verification

Take a power of two $m$ at least the length of $B$ in pairs. Use two
blocks of $m$ pairs, one equal to $I^m$ and the other equal to $B$
padded on the right with copies of $I$. They have distinct parity
words. For $b\ge2$ a power of two, choose either block independently
$b$ times. All $2^b$ words close by the preceding argument.

The total length $2mb$ is a power of two. A shorter period is possible
exactly when the two halves of the parity word agree. There are
$2^{b/2}$ such choices. Each remaining word forces least period $2mb$
and at most $2mb$ choices represent the same cycle up to rotation.
Taking $m=32$ works for all the listed witnesses.

Run `python3 -B claude/machines/switch_paths.py` from the repository
root. The script verifies each witness and constructs the starting
integer by expanding the polynomial recurrence. It replays the literal
carry rule for every primitive block choice with $b=2,4,8$. The count
is a lower bound. The test makes no assertion that these new families
transfer to higher switches using the earlier rescaling.

**Research target.** Does such a second return exist for every
$k\ge5$, or at least for an unbounded set of $k$? A construction
taking a path at one width to paths at larger widths would give
a theorem beyond any finite table. A failed search up to a chosen
length does not establish absence.

One can split the problem. Suppose two return walks at 1 have weights
$u>0$ and $-v<0$. Take $v$ copies of the first and $u$ of the second.
Their concatenation meets the test, since its first part has positive
weight and so cannot consist entirely of 10 pairs. For instance at
$k=6$ the controls 100011101 and 10110 return with weights 1 and
$-1$ respectively. Thus it would suffice to find a surplus and a
deficit of odd steps at the same widths. The two walks can have
different lengths.
