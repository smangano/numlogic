# One positive return suffices at a fixed carry switch

15 December 2026. This is a reduction of the [two-path problem](switch-paths.md).
It includes a Lean proof for the low graph, a separate proof of the
integer cycle consequence and an obstruction to copying one word between
nearby widths.

**Target.** Find arbitrarily large $k$ for which the *same* machine
$H_k$ has exponentially many positive integer cycles along an unbounded
sequence of least periods. The [earlier transfer](switch-family.md)
selects higher positions separately for each period.

**Reduction.** At each width $k\ge2$ it suffices to find a return of
strictly positive weight to low residue **zero**. The weight is the
number of odd inputs minus the number of pairs. This is a condition
on low residues, so the integer at the start can be a positive multiple
of $2^k$. The construction of such positive returns at unbounded widths
is open here.

## The two negative returns

Set $Q=2^k$, $r=\lfloor k/2\rfloor$, $b=2^{k\bmod 2}$, so $Q=4^rb$.
At a residue $L$ each pair uses a control $a$ in $\{0,1\}$. With $T$
the ordinary shortcut step, set

$$M=(T(L)+aQ/2)\bmod Q,\qquad N=T(M)\bmod Q.$$

The pair reads the parities of $L,M$ and moves to $N$. If $L$ is odd
and $3L+1\ge2Q$ the control must be 1. The remaining choices are free.
The [pair proof](../SmallMachinePairCarry.lean) checks these equations
against the actual switched step with the alternating high bits of
the [construction](switch-paths.md#why-the-extra-carry-works).

At residue 0 the control 0 is an idle pair, with two even ticks.
There is also a return with **exactly one odd tick**. Choose control 1
for $r+1$ pairs. For $0\le i\le r$, after $i$ pairs the residue is

$$L_i=(Q-4^{r-i}b)/3.$$

For $i<r$ this is a multiple of four. Both ticks are even and
$L_{i+1}=L_i/4+Q/4$. At the last pair the possibilities are

| Width | $L_r$ | $M$ | Final parities | $N$ |
|---|---:|---:|:---:|---:|
| even | $(Q-1)/3$ | 0 | 10 | 0 |
| odd | $(Q-2)/3$ | $(2Q-1)/3$ | 01 | 0 |

The two returns have weights $-1$ and $-r$. Their different odd
counts let us control the block length as well as the weight.

## Turning one positive return into two blocks

Suppose a walk $P$ returns to 0 with $t$ odd ticks and weight $u>0$.
It has $t-u$ pairs. For any sufficiently large target length $m$ in
pairs, write $m=nt+j$ with $0\le j<t$. Concatenate

* $n$ copies of $P$,
* $j$ copies of the one-odd return,
* $nu-rj$ idle pairs.

The total is $m$ odds and $m$ pairs. For $m\ge (rt+1)t$ there is at
least one idle pair to spare. Put that pair at the beginning or at the
end. The sequences of odd counts per pair differ, since a finite list
commuting with a single zero consists only of zeros, and $m>0$.
Thus the two blocks have different parity words.

[Lean verifies this implication](../SmallMachineZero.lean) for every
sufficiently large length. A positive loop at another residue also works
if there are paths to and from 0. Repeat the loop enough times to pay
for both connecting paths. This is the theorem `via_detour`.

**Integer cycles, on paper.** Fix a sufficiently large power of two $m$.
For any power of two $h\ge2$, concatenate either block independently
$h$ times. This is a balanced closed walk of $s=mh$ pairs. The existing
[high-bit closure proof](switch-paths.md#why-the-extra-carry-works)
uses $z^s+(1+z)^s=1$ over the two-element field. It applies without
change at residue 0. Every orbit contains an odd tick and therefore
cannot contain the fixed point zero. Among the $2^h$ words, precisely
$2^{h/2}$ repeat their first half. Since $2mh$ is a power of two,
the others force least period $2mh$. There are at least

$$\frac{2^h-2^{h/2}}{2mh}$$

distinct cycles up to rotation. The rate can depend on $k$ and on the
positive return.

## The route through residue 1 remains available

[Lean also checks](../SmallMachineReturns.lean) how to join two
opposite signs at 1. For positive weight $u$ and negative weight $-v$,
take $v$ copies of the first walk and $u$ of the second. The joined
walk has weight zero with a strictly positive prefix, so it differs
from repeating 10.

For every $k\ge5$ there is a negative path from 0 to 1.

* For even $k=2r$, use a 1 and $r-1$ zero controls. The first pair
  inserts $Q/4$ and the remaining pairs repeatedly divide by four.
* For odd $k=7+2j$, use 101 then $j$ zeros. These pairs insert two
  bits and shift down to 34. The remaining zero controls give
  $34\to26\to20\to5\to4\to1$, in pairs.
* At $k=5$, 101 leads to 26 and the same tail works.

Consequently **any** path from 1 to 0 suffices for a negative return
at 1, since we can wait at 0 as long as necessary. This leaves a
connectivity problem if using the original base. The reduction at
zero avoids that problem when a positive return there is available.

## A restriction on induction by copying one word

**Paper proof.** Suppose the same nonalternating parity word is a
closed walk based at 1 at widths $K>k\ge3$, with identical starting
phase and grouping. Then $K-k$ is divisible by four.

First the two low walks agree modulo $2^k$ at every tick. Indeed they
agree in parity. In a step the output doubled is the affine branch
numerator plus a multiple of $2^k$. Its slope is odd. Agreement of
the outputs modulo $2^i$ therefore gives agreement of the inputs
modulo $2^{\min(i+1,k)}$. Pull this back repeatedly around the cycle.
At each intermediate row $M$ the next tick is uncontrolled, so its
doubled equation holds modulo $2^{k+1}$. The two intermediate rows
therefore agree modulo $2^{k+1}$. In particular bit $k$ of every
intermediate residue at width $K$ must be zero.

Until the first control 1 the larger walk stays at 1. That control
gives $M_0=2+2^{K-1}$. Subsequent intermediate rows satisfy
$M_{j+1}\equiv T^2(M_j)\pmod{2^{K-1}}$. For $0\le j\le\lfloor(K-k)/2\rfloor$,

$$M_j\equiv 2+3^j 2^{K-1-2j}\pmod{2^{K+1-2j}}.$$

This follows by induction, as each relevant pair from the intermediate
row follows even then odd and loses two bits of precision. If $K-k$
is odd, the last displayed row has bit $k$ equal to 1. If $K-k=2j$
with $j$ odd, its perturbation is $3^j2^{k-1}$ with $3^j\equiv3\pmod4$,
again setting bit $k$. This proves necessity. The argument allows the
controls to differ. It says nothing about an induction that changes
the parity word or the grouping.

## Reproduction and scope

Run `python3 -B claude-machines/audit_returns.py`. The [audit](../claude-machines/audit_returns.py)
rebuilds the Lean dependencies, checks 28 axiom reports, then runs the
[integer replay](../claude-machines/switch_zero.py). Lean checks the
two-tick equations, the low-graph reductions and these particular
positive returns at 0, with controls in time order.

| $k$ | Controls | Weight | Replayed least period |
|---|---|---:|---:|
| 5 | 1010001010101101 | +1 | 1024 |
| 8 | 101101010000100010010101 | +1 | 256 |

The replay uses a second positive return at 8 to keep the example
short. The individual periods and the high-bit closure argument are
outside the Lean results. No conclusion about ordinary Collatz
convergence follows.
