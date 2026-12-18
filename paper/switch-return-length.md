# Closing this family takes a growing number of pairs

15 December 2026. This is a counting argument on paper. It uses the
[low graph](switch-zero.md), the [long odd run](switch-credit.md)
and the intermediate-row idea from [the parity motif argument](switch-motifs.md).
[Lean checks the backward divisibility and lower-half test](../lean/SmallMachineReverse.lean).
The counting argument below is outside Lean.

## Statement

Take the positive open walk produced by `program(k)` in
[switch_credit.py](../claude/machines/switch_credit.py). Allow **every**
legal replacement of its last $r=\lfloor k/2\rfloor$ controls. Let
$L(k)$ be the minimum number of further pairs needed to reach zero
from any of these endpoints, regardless of weight. Set $L(k)=\infty$
if there is no such path. Allow a zero-length return.

**Theorem.** The widths $k$ with $L(k)\le (\log_2 k)/12$ have natural
density zero. In particular a uniformly bounded number of extra pairs
cannot work. The same statement holds within any fixed arithmetic
progression of widths with positive step.

The bound does not rule out a linear-time return. It also says nothing
about a different initial word that lacks the long odd run.

## What any short return would encode

Let $Q=2^k$ and $p=k\bmod2$. Count ticks from the end of the $r$
loading pairs. For $k\ge25$ the read phase runs for $k+m$ ticks,
where $m=2j-p$ and $5\le j\le13$. Ticks $5+p$ through $k-1$ are
all odd. The endpoint replacements leave all these parities intact.

If a further $n$ pairs reach zero, let $v$ be the parity word from
tick $k$ up to but excluding the final zero row. Its length is
$d=m+2n$. We will bound the number of possible widths for **each**
fixed $v$. No choices of control wires have to be counted separately.

Pull zero back through $v$ using the rational inverse branches
$z\mapsto2z$ and $z\mapsto(2z-1)/3$. The result is $-B/3^s$, with
$s$ the number of ones in $v$. If $s=0$ then $B=0$. Otherwise $3$
does not divide $B$. Indeed the first odd branch encountered backwards
makes numerator 1 in absolute value. Each later branch doubles the
numerator, possibly adding the old denominator, a multiple of 3.
Also $0\le B/3^s\le2^d-1$ by induction on the word length.

Move $a\ge1$ ticks further back into the all-odd part. The new row
has rational value $-N_a/D_a$, where

$$D_a=3^{s+a},\qquad N_a=D_a+(B-3^s)2^a.$$

This follows by iterating $z+1\mapsto 2(z+1)/3$ backwards.
Here $N_a>0$ and $3\nmid N_a$, including when $s=0$.

## A test at every other row

An actual row $x$ corresponding to $-N/D$ must satisfy
$Q\mid Dx+N$. This follows backwards from the endpoint, since
doubling the transition removes the control modulo $Q$. At an odd
tick the outgoing wire is zero, so in fact $2Q\mid Dx+N$ there.
These are the statements `backward` and `unwired` in
[SmallMachineReverse.lean](../lean/SmallMachineReverse.lean).

Choose $a=1,3,5,\ldots$ for even $k$ and $a=2,4,6,\ldots$ for odd
$k$. Then tick $k-a$ is odd. As long as $N_a<Q$, an actual row
$0\le x<Q$ would require

$$D_ax+N_a=2Qh,\qquad 0\le h<D_a/2.$$

Indeed $2Qh<(D_a+1)Q$ and $D_a$ is odd. This places the unique
representative $h=N_a(2Q)^{-1}\bmod D_a$ in the lower half.

Fix the parity $p$ of the width and write $k=2u+p$. At exponent
$e=s+a$ the test depends on $u$ modulo $3^{e-1}$. The order of 4
modulo $3^e$ is $3^{e-1}$, since $4-1=3$ and cubing increases the
valuation of the difference from 1 by one. To see this, expand
$(1+3^i b)^3$ for $i\ge1$ and $3\nmid b$.

The next test increases $e$ by two. Above any old class there are
nine lifts of $u$. For the **new** row, the corresponding nine
values of $h$ are distinct because its numerator is a unit modulo 3.
They agree modulo $3^e$, so are equally spaced modulo $3^{e+2}$.
At most five lie in the lower half. Thus after $l$ tests, the
proportion of surviving classes at the final modulus is at most
$(5/9)^{l-1}$. We used no assumption about independent bits.

## Counting all short words at once

For integer $h\ge1$ let

$$X_h=3^{26+14h},\qquad d_{\max}=26+4h,\qquad l=5h.$$

Count widths through $X_h$ admitting a return in at most $2h$ extra
pairs. We may set aside $O(h)$ small widths. Specifically, if
$k>3d_{\max}+4l+8$, the all-odd stretch includes all $l$ tests and
$N_a<Q$ throughout, since $a\le2l$ and
$N_a\le (1+2^d)3^{d+a}$.

The final exponent $e$ is at most $d_{\max}+2l=26+14h$.
Consequently the period $3^{e-1}$ is at most $X_h$. Counting even
an incomplete period, each fixed $v$ and width parity admits at
most $2X_h(5/9)^{l-1}$ widths. There are fewer than $2^{d_{\max}+1}$
binary words of length at most $d_{\max}$. The fraction of successful
widths is therefore bounded by

$$O(h/X_h)+O\!\left(\big[16(5/9)^5\big]^h\right).$$

The base $50000/59049$ is strictly below 1. For large $h$,
$(\log_2 X_h)/12<2h$ since $14\log_2 3<24$. This proves the
claimed bound along $X_h$. It also holds between these cutoffs
because the ratio $X_{h+1}/X_h$ is constant. Restricting to a
fixed arithmetic progression preserves the density-zero conclusion.
