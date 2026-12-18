# When one return works at two consecutive widths

For $Q=4^r$, a small change to the allowed controls gives an **exact
correspondence of weighted returns** between the graphs at $Q$ and $2Q$.
It lets us check a positive return at widths 48 and 49 with a single
certificate. Together with [the earlier returns](switch-home.md), this
proves the existence of a positive closed walk at zero for **every width
from 5 through 49**. It is a result for the [carry switch](switch-zero.md).

## The extra restriction

Let $T$ denote shortcut Collatz. At modulus $Q$ the pair with control
$a$ takes $x$ to the middle value $n=(T(x)+aQ/2)\bmod Q$ and then to
$T(n)\bmod Q$. Its weight is the number of odd inputs minus one.

At the **smaller width**, keep the usual rule forbidding control 0
at an odd $x$ with $3x+1\ge 2Q$. Add one more rule. At an odd $x$
with $3x+1<Q$, forbid control 1. Thus at even $x$ either control works,
and at odd $x$ we have the following choices.

| Range | Available controls |
|---|---|
| $3x+1<Q$ | 0 |
| $Q\le3x+1<2Q$ | 0 and 1 |
| $2Q\le3x+1$ | 1 |

At the **larger width**, require every pair boundary, including the
start and end, to lie below $Q$. Middle values may use the full range
below $2Q$.

[SmallMachineShared](../lean/SmallMachineShared.lean) proves the correspondence.
These restrictions matter. For example, when $Q>4$ the new rule at
the smaller width leaves vertex 1 with only the self-loop. The
[earlier adjacent-width observation](switch-home.md) required a whole
phase of parities to be even. This version allows odd inputs in both
phases and can support positive weight.

## How to change widths

Suppose the larger start is $m<Q$, and put $x=T(m)\bmod Q$.
Its middle value can be either $x$ or $x+Q$. To realize a particular
choice $x+aQ$, use the larger control

$$b=a\mathbin{\mathrm{xor}}\lfloor T(m)/Q\rfloor.$$

This is always legal at $m<Q$. The next larger start is
$T(x+aQ)\bmod 2Q$. It lies below $Q$ exactly for the entries of the
table above and the two choices at even $x$. Whenever this happens it
equals the smaller middle $n$. Thus the two records agree again, with
the smaller start $T(n)\bmod Q$.

The two records read the same parities shifted by one tick. On a path
from $m$ to $n$ at the larger width, the corresponding smaller path has
weight

$$w_{\rm small}=w_{\rm large}+(n\bmod2)-(m\bmod2).$$

Also $T(m)\bmod Q=0$ for $0\le m<Q$ implies $m=0$, because
$Q\equiv1\pmod3$ excludes $3m+1=2Q$. We get two useful equivalences.

* A return from 0 to 0 of weight $w$ at the smaller width is equivalent
  to one of weight $w$ at the larger width, with the stated restrictions.
* For $Q>2$, a return from 2 to 0 of weight $w$ at the smaller width
  is equivalent to one from 1 to 0 of weight $w+1$ at the larger width.

These are [theorems returns and fixed](../lean/SmallMachineShared.lean).
The actual control strings can differ. As a small example take $Q=16$.
Start the smaller machine at 2 and use control 1. The middle is 9 and
the next start is 14. Start the larger machine at 1 and use control 1.
The middle is 18 and the next start is 9. The new starting points
satisfy $T(9)\bmod16=14$.

## A loop that admits the extra restriction

At $k=8+10j$ put $Q=2^k$. The following walk always gains one unit.
The first and second rows have weights 0 and 1 respectively.

| Start | Control | Middle | End |
|---|---:|---|---|
| $(9Q-38)/11$ | 1 | $(10Q-19)/11$ | $(4Q-23)/11$ |
| $(4Q-23)/11$ | 0 | $(6Q-29)/11$ | $(9Q-38)/11$ |

[Lean verifies](../lean/SmallMachineSharedLoop.lean) this loop for every
$j\ge0$. Any two connecting paths satisfying the extra rule now suffice
to produce positive returns at **both** widths $8+10j$ and $9+10j$.
We have checked the following connections.

| Widths | Pairs out | Weight out | Pairs home | Weight home | Laps for final +1 |
|---|---:|---:|---:|---:|---:|
| 8 and 9 | 15 | −8 | 25 | −10 | 19 |
| 18 and 19 | 35 | −13 | 33 | −10 | 24 |
| 28 and 29 | 46 | −24 | 42 | 0 | 25 |
| 38 and 39 | 56 | −20 | 53 | 0 | 21 |
| 48 and 49 | 60 | −35 | 64 | +8 | 28 |

[SmallMachineSharedSeries](../lean/SmallMachineSharedSeries.lean) combines the
proofs through 49. It also checks 23 paths from 2 to 0, yielding the
23 corresponding paths from 1 to 0, for every $2\le r\le24$.
The [counting argument](switch-fixed-length.md) explains why finitely
many parity endings cannot handle all these fixed starts as width grows.

For 48 and 49 the result concerns positive closed walks based at zero.
The [first-return results for specified endpoints](switch-home.md)
and the check that **every** start gets home still go through width 47.
An all-width proof needs a way to construct connections. The correspondence
by itself does not allow iteration to arbitrary widths.

## How the search avoids a large table

In the first $r$ pairs from any fixed start $x$, the parities are already
fixed. A pair of parities $p_i,q_i$ with two wrap counts $c_i,w_i$
contributes the correction $d_i=3^{q_i}(a_i-2c_i)-4w_i$ to the doubled
tick equations. Put $D_i=3^{\sum_{j>i}(p_j+q_j)}$, counting just the
remaining pairs in the prefix. After $r$ pairs the target $y$ satisfies

$$y-T^{2r}(x)=\sum_{i=0}^{r-1}4^i d_iD_i.$$

Because $D_i$ is odd, the low bit of the remaining difference determines
the next control. Simulate that pair, subtract $d_iD_i$, check divisibility
by four, then divide by four. This recovers or rejects the entire prefix
with no table. Unsigned arithmetic modulo $2^{64}$ preserves enough low
bits for $2r\le60$. At $x=0$ the test simply checks that the base-four
digits are all 0 or 1.

[The C++ search](../claude/machines/switch_shared.cpp) uses this test on
the backward tree from the desired endpoint. An unsuccessful search
does not establish impossibility. Every reported control list is replayed
directly, and the proof uses only the resulting witnesses.

## Reproduce

Run from the repository root. The Python audit reconstructs the paths
at both widths and checks the Lean proofs and their axioms. The C++
commands regenerate the width-48 connectors and a route from 2.

```sh
python3 -B claude/machines/audit_shared.py
c++ -O3 -std=c++17 claude/machines/switch_shared.cpp -o /tmp/shared
/tmp/shared 48 0 230297708217806 42
/tmp/shared 48 230297708217806 0 42
/tmp/shared 48 2 0 42
```
