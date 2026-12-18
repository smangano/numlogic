# Fixed encounters at every even width, with bounded odd count

Use the [encounter moves](switch-encounters.md) A and B. A fixed point
means a surviving encounter $X$ at which **one specified move** returns
to $X$. Count the odd inputs $S$ among all shortcut ticks of that move,
including middle ticks. This differs from the window count $F$.

**Theorem.** For either move and fixed $S$, there are finitely many
fixed points over **all** even widths $k\ge6$. Writing $n$ for the
number of pairs in the move, we have

$$
 n\le S+(S-1)3^{S-1}.
$$

We also get $n=O(S\,3^{S/2})$ by counting the possible control blocks.
The integer $T^{2n}(X)$ together with $S$ and the choice of move
determines the entire fixed point, including its width. It takes at
most $4\cdot 3^S+5$ candidate integers to find all fixed points of
one move for this $S$. Here $T$ is the ordinary shortcut Collatz map.

This does not put a uniform bound on $S$. A closed set of encounters
could contain longer cycles of both moves. The result concerns the
simplest possible cycles of each move separately.

## One period of lookahead

Write $Q=2^k$ and take

| Move | $n$ | $C=Q/4^n$ |
|---|---|---|
| A | $k/2$ | 1 |
| B | $k/2-1$ | 4 |

Repeat the fixed move indefinitely. At each pair let $x$ be its start,
$m$ its middle and $x'$ its end. Let $p,q$ be the parities of $x,m$.
With first control $a$ and wrap indicators $c,w$,

$$
m=T(x)+(a-2c)Q/2,\qquad x'=T(m)-wQ.
$$

Number pairs from zero. The encounter has $p=1$ only at pair 1,
whose input we call $Y$. At pair zero, $q=1$ because the ordinary
successor is forced, which requires an odd middle. B changes the
control there but preserves this parity. Thus $2\le S\le n+1$.
The first $2n$ input parities from **any tick** are the ordinary
ones. A change by a multiple of $Q/2$ after a tick cannot affect
any of the first $k$ input parities, since each subsequent tick
loses at most one power of two from the difference.

Put $M=3^S$, $D=CM$ and $h=h(x)=T^{2n}(x)$. Expanding the ordinary
iteration gives

$$
 h=D x/Q+\delta,\qquad 0<\delta<23/4,\qquad
 \delta(Y)<2,\qquad D/Q\le27/16.
$$

Indeed, start the constant term at zero and update it at each pair by
$(3^{p+q}\delta+3^q p+2q)/4$. Each $p=0$ pair preserves both
$[0,2)$ and $[0,23/4)$. The sole $p=1$ pair sends $[0,2)$ below
$23/4$, or sends zero to at most $5/4$ when it comes first. There is a
positive contribution. Finally $D/Q=3^S/4^n\le3(3/4)^n$ and $n\ge2$.

A rotation of this ordinary lookahead gives the key equations

$$
 v=h+(a-2c)D/3^p,\qquad
 v\bmod2=p,\qquad T(v)\bmod2=q,\qquad
 h(x')=T^2(v)-wD. \tag{1}
$$

For the first, $v=T^{2n-1}(m)$ because the difference at the middle
is multiplied by $3^{S-p}/2^{2n-1}$. Its parity equals $p$ by
periodicity and the same agreement of ordinary and controlled
parities starting at the middle. Likewise
$T^{2n-1}(x')=T(v)-2wD/3^q$ has parity $q$. Applying $T$ once
more proves the final equality.

## Recovering controls and wraps without the width

The ordinary free control $P_k(x)$ is $h\bmod2$ for A and
$T^2(h)\bmod2$ for B. For B the latter equals
$\lfloor h/4\rfloor\bmod2$ when $h$ is even. B complements the
free control only at pair zero. Pair 1 is forced for A and free for B
by the encounter test and the spacing of the two successors. All
other inputs are even.

First, **no pair starts with $h=2$**. For A this value cannot occur at
the forced $Y$, since $3Y+1\ge2Q$ and $D\ge9$. At any even input
with $h=2$, A chooses zero, and (1) gives $h(x')=2$ since the
successor cannot wrap. This would persist to $Y$. For B, (1)
gives $h\equiv p\pmod2$ since $4\mid D/3^p$. An even input with
$h=2$ persists in exactly the same way until $X$. At $X$ the ordinary
control would be zero. Its forced successor would require
$X\ge(8Q-10)/9$, inconsistent with $X<2Q/D$.

At **even inputs**, $c=0$. Compute $v$ and $q$ from (1).
For $q=0$ the second tick cannot wrap. For $q=1$ set
$z=T^2(v)=(3v+2)/4$. If $a=0$ the second tick cannot wrap
and $z\le D+2$ since $h\le D+5$ and $D\ge9$. For $a=1$
the wrap test $3x+2\ge Q$ is equivalent to

$$
 h-D/3\ \ge\ \delta-2D/(3Q).
$$

The left side is $2\bmod4$ since $v=h+D\equiv2\pmod4$. A value
at most $-2$ precludes wrapping and a value at least 6 forces it.
At the sole intermediate value 2 we have $z=D+2$. Wrapping would
produce the excluded value $h(x')=2$. Thus in every case with
$q=1$ the wrap indicator equals $[z>D+2]$.

At **pair 1**, A has $a=c=1$. For B, $c=0$ if $a=0$. Otherwise the
first wrap test $3Y+1\ge Q$ becomes
$h-D/3\ge\delta-D/(3Q)$. The left side is odd, and cannot be 1.
Indeed the preceding $p=0,q=1$ pair gives $h(Y)\equiv2\pmod3$
by (1), and $3\mid D/3$. Values at most $-1$ preclude wrapping
and values at least 3 force it, since $\delta(Y)<2$.
Consequently B uses $c=a[h>D/3+1]$.

Again $q=0$ precludes a second wrap. For $q=1$ set
$z=T^2(v)=(9v+5)/4$. Now the second wrap test is

$$
 h-(4-3a+6c)D/9\ \ge\ \delta-5D/(9Q).
$$

The left side equals $v-4D/9$, hence is $3\bmod4$ because
$v$ and $T(v)$ are odd. The right side is strictly between $-1$
and 2. The test therefore holds exactly when the left side is at
least 3, again equivalent to $z>D+2$.

## Locating the return and bounding the length

Start with a candidate $h(X)$, process pairs 0 and 1, and reserve
$S-2-q(Y)$ more middle ones. All later pairs until the return are
even at the start. Process them by (1), consuming a unit whenever
$q=1$. The first $q=1$ **after** the budget has been consumed must
be pair $n$, back at $X$. This remains valid for B because $4\mid D$,
so the exceptional choice at $X$ cannot affect $q$ in (1).
Thus there is at most one possible $n$. Reject a wrong returning
$h$ or any failed parity condition.

For termination, consider a run of $p=q=0$ after pair 1. Each $h$
there is a unit modulo 3. The odd-start pair yields
$4h(x')\equiv1$ or $2\pmod3$ by (1), and later pairs either
preserve nondivisibility or give $4h(x')\equiv2\pmod3$.
Also $4\mid v=h+aD$ on the run, so $C\mid h$. Set $g=h/C$.
At adjacent positions in the run,

$$
 4g_{i+1}=g_i+a_iM.
$$

From the second position onward $0<g_i\le M/2+5/4$ by
$h\le D+5$. Modulo $M$, successive $g_i$ multiply by the inverse
of 4. The order of 4 modulo $3^S$ is $3^{S-1}$, since
$4^{3^j}-1$ is divisible by exactly $3^{j+1}$ by induction using
the difference of cubes. These powers therefore exhaust the units
congruent to 1 modulo 3. A run longer than $3^{S-1}$ would, from
its second position onward, hit $M-1$ or $M-2$ modulo $M$.
Both are too large for the bound above, even at $M=9$.

After the first two pairs there are at most $S-2$ more middle ones
and at most $S-1$ intervening or terminal zero runs. This proves the
stated length bound. The checker uses the still safe, looser limit
$D+5$ on each run.

A bit-counting argument improves the length bound. Let $d$ be the
smallest integer with $4^d>M/2+5/4$, and let $H$ be the length of a
zero run. Since $H\le3^{S-1}$, the $g_i$ within the run are distinct
modulo $M$. At any position after the first with at least $d$ further
positions in that run, expansion of the recurrence gives

$$
g_i\equiv-M\sum_{j=0}^{d-1}a_{i+j}4^j\pmod{4^d}.
$$

The right side specifies $g_i$ exactly because $0<g_i<4^d$.
Consequently the $H-d-1$ available starting positions, if any, must
have different binary control blocks of length $d$. There are only
$2^d$ such blocks. We obtain

$$
 H\le\min(3^{S-1},2^d+d+1),\qquad
 n\le S+(S-1)\min(3^{S-1},2^d+d+1)=O(S\,3^{S/2}).
$$

Finally write the input parity word as $b_0,\ldots,b_{2n-1}$.
Starting from $R_0=0$ compute
$R_{j+1}=3^{b_j}R_j+2^jb_j$. Then

$$
 X=(4^n h(X)-R_{2n})/M.
$$

This reconstructs the only possible residue. Check integrality and
range, then replay the actual guard, encounter test and move. The
search generates necessary candidates. The replay proves sufficiency.

## Search filters and computation

The checker narrows the range of $h(X)$ by considering the ordinary
control $a_0$, even when B will change it. The ordinary successor must
be forced. It has the form $(3X+3a_0Q+2)/4$ with no wrap, since a wrap
would give a value below $Q/2$.

* For $a_0=1$ this requires $X<(Q-2)/3$, hence $h(X)\le D/3+5$.
* For $a_0=0$ it requires $X\ge(8Q-10)/9$, hence
  $h(X)>8D/9-2$ by $D/Q\le27/16$.

For A we need $h(X)+a_0D\equiv2\pmod8$, since the middle is odd
and $h(Y)=(3(h(X)+a_0D)+2)/4$ must be even by the survival test.
Also $(2D-2)/3<h(Y)<D+2$ from the forced condition and the bound
on $\delta(Y)$. For B we have $h(X)\equiv2\pmod4$ from (1), so
$h(X)\equiv2+4a_0\pmod8$. The checker rounds lower bounds down
before scanning the indicated progression. Its high range starts at
$8\lfloor(8D/9-2)/8\rfloor+2$, which includes every admissible
integer congruent to 2 modulo 8.

Run from the repository root.

```sh
c++ -O3 -std=c++17 claude/machines/switch_fixed.cpp -o /tmp/fixed
/tmp/fixed 20 > /tmp/fixed.txt
python3 -B claude/machines/audit_fixed.py < /tmp/fixed.txt
```

The C++ checker uses signed 64-bit arithmetic and restricts $S$ to
at most 24. Then $D<2^{41}$, and even the looser pair counter is at
most $S+(S-1)(D+5)+1$. The Python replay uses arbitrary precision.
The following is an exhaustive computation outside Lean for $S\le20$
over every even width $k\ge6$. All ten candidates passed replay.

| Move | $S$ | $k$ | $h(X)$ | $X$ |
|---|---:|---:|---:|---:|
| A | 2 | 6 | 1 | 6 |
| A | 4 | 8 | 74 | 230 |
| A | 14 | 38 | 250769 | 14411697734 |
| B | 7 | 18 | 2846 | 85262 |
| B | 6 | 24 | 350 | 2013486 |
| B | 11 | 32 | 44318 | 268624782 |
| B | 12 | 44 | 603614 | 4995319040686 |
| B | 19 | 58 | 285180062 | 17680521715936526 |
| B | 14 | 70 | 5099006 | 314649945869779520782 |
| B | 20 | 90 | 3489381662 | 309715541224408312661403822 |

No listed fixed point is fixed by the other move. In particular a
common fixed point would require $S_B\ge21$ and $S_A\ge22$.
Indeed the two moves agree on the first $k-2$ input parities, and
the extra pair for A must have the parities of $X$ at the return
of B, namely $0,1$. Thus $S_A=S_B+1$ at any common fixed point.

**A single switch can leave a survivor.** At widths 70 and 90 the
listed B fixed points both survive A. From each of those new
encounters, A and B both fail the test. Hence those two fixed points
have depth exactly two. Every other entry has depth one. [Lean verifies both delayed exits](../lean/SmallMachineReturnExamples.lean).
A closed set of surviving encounters at even width therefore cannot contain
a fixed point of either move with $S\le20$.
