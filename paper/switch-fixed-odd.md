# Fixed encounters at every odd width for bounded odd count

This complements the [even-width search](switch-fixed.md). Let one
[return move](switch-return-words.md) fix a passing encounter at odd
width $k\ge5$. Write $Q=2^k$, $n$ for its length in pairs, $S$ for
its total number of odd inputs, and $D=3^S$. Then

$$
 n\le(S-1)3^{S-1}.
$$

The classification uses ordinary integer arithmetic outside Lean.
It concerns fixed points of one move. Longer cycles remain possible.

## Rotate by one tick

Repeat the move. Start each two-tick block at the **middle** $m$ of a
pair, then read the next pair start $x$ and end at its middle $m'$.
Let $q=m\bmod2$, $p=x\bmod2$. With control $a$ and wrap indicators $w,c$,

$$
 x=T(m)-wQ,\qquad m'=T(x)+(a-2c)Q/2.
$$

Exactly one block has $q=1$, the one starting at the encounter middle
$m_0$. It has $p=1$. Indeed both moves see the prescribed middle
parities up to tick $k-2$, and A appends a final zero at tick $k$.
Thus $2\le S\le n+1$.

The first $2n$ ordinary parities starting at any $m$ agree with the
controlled inputs. A first-tick wrap adds a multiple of $Q$ and a
second-tick control adds a multiple of $Q/2$. Each further tick can
remove at most one power of two from a difference. These changes
therefore cannot affect the inputs at offsets 0 through $k$.
For A, $2n=k+1$, and for B, $2n=k-1$.

Put $h=T^{2n}(m)$ and $\lambda=Q/2^{2n-1}$, which is 1 for A and 4
for B. Transport the first correction through $2n-1$ ticks and the
second through $2n-2$. Periodicity gives

$$
\begin{aligned}
 v &= T^{2n-1}(x)=h-\lambda w D/3^q,\\
 z &= T^{2n-2}(m')=v+\lambda(a-2c)D/3^{q+p},\\
 z\bmod2 &=q,\qquad T(z)\bmod2=p,\qquad h'=T^2(z).
\end{aligned}
$$

The last two parities are $q,p$ since the same block recurs at the
end of the shifted period. The ordinary wire at $x$ is $v\bmod2$
for A or $T^2(v)\bmod2$ for B.

Also $h=Dm/4^n+\delta$ with $0<\delta<23/4$. The contribution from
ordinary odd increments starts at zero. A block with $q=0$ sends it
to $\delta/4$ or $(3\delta+2)/4$, preserving the bound 2 before the
unique 11 block. The latter sends it to $(9\delta+5)/4<23/4$, and
subsequent blocks preserve this larger bound. Thus $1\le h\le H$ with
$H=\lfloor D/2\rfloor+6$ for A and $H=2D+6$ for B.

Whenever $p=1$, the last odd tick gives $h'\equiv2\pmod3$. For a 00
block, $4h'=h+\lambda aD$, preserving that residue. Consequently
**every** $h$ on the cycle is 2 modulo 3.

## Bounding runs of zeros

On a run of 00 blocks, successive $h$ values multiply by $4^{-1}$
modulo $D$. The order of 4 modulo $3^S$ is $3^{S-1}$, since cubing
increases the power of 3 dividing $4^{3^j}-1$ by exactly one.
A full period would visit every residue equal to 2 modulo 3.

* For A the residue 2 modulo $D$ would require $h=2$ because $H<D+2$.
  This gives $a=0$ and $z=2$, which has $p=1$.
* For B a 00 block requires $4\mid h$. The residue $2D-4$ modulo
  $D$ has no representative divisible by four in $[1,2D+6]$.
  The only even representative there is $2D-4$ itself.

There are $S-1$ blocks with at least one odd input and at most
$S-1$ intervening runs. This proves the bound on $n$.

## Enumerating the possibilities

At the encounter the ordinary middle $m_*$ gives a forced successor
$Y=T(m_*)$. A wrap there would put $Y$ below $Q/2$. Thus

$$
 (4Q-5)/9\le m_* < (2Q-1)/3.
$$

Write $h_0=T^{2n}(m_0)$. The following filters allow slack since
$D/4^n\le3(3/4)^n\le27/16$.

**Move A.** Here $m_0=m_*$ and $2D/9-1\le h_0\le D/3+6$. In the
11 block $w=0$, $a=c=1$, hence $z=h_0-D/9\equiv3\pmod4$.
Every other block has $x=m/2<Q/2$, so it is free with $a=h\bmod2$.
Try $p=0$ with $z=h+aD\equiv0\pmod4$ or $p=1$ with
$z=h\pm aD/3\equiv2\pmod4$. This includes both possible wraps.
The branch records $p$ and advances by $h'=T^2(z)$.

**Move B.** Here $m_0=m_*\pm Q/2$. In the low case $m_0<Q/6$,
$h_0\le D/3+6$ and $w=0$. In the high case
$m_0\ge17Q/18-5/9$, $h_0\ge17D/9-1$ and $w=1$. The next input $x$
is below $Q/4$ in the low case and between $(5Q-4)/12$ and $Q/2$
in the high case. It is free, so $a=T^2(v)\bmod2$ and $c=aw$.
Use the displayed recurrence for $z,h'$.

Here $h_0\equiv3\pmod4$ since $z\equiv3\pmod4$. Also $Y-x$
is $3Q/4$ in the low case and $Q/4$ in the high case. Transporting
that difference for $2n-1$ ticks gives $T^{2n-1}(Y)=h_0+D$ or
$h_0-D$, respectively. Survival requires $T^k(Y)$ even.
For even $u$, $T^2(u)$ is even exactly when $u\bmod8$ is 0 or 2.
Since $D\bmod8$ is 1 or 3, this forces $h_0\bmod8$ to be 7 in
the low case and 3 in the high case.

For each remaining block $q=0$, so $h$ is even, $p$ is its second
binary digit and $u=T^2(h)$ gives $h'=u+(a-2c)D$. Again $x=m/2$
is free. For a continuation take $a=u\bmod2$. For the last block
take its complement, since the next control begins another B.
Try both wraps when $a=p=1$, otherwise $c=0$. In the implementation
the final test accepts $h_0=u,u+D$ or, for $p=1$, $u-D$. The required
parity of $h_0$ already fixes the complemented wire.

**Termination and replay.** Each search stops branches exceeding the
odd count or the bound on $h$. The proof about 00 runs applies to
the generated continuations too, since the 11 block sets the residue
2 modulo 3. The witness buffer aborts the whole program on overflow,
without discarding any branches. For each return to $h_0$ with
exactly $S$ odd ticks, form the parity word $b_0,\ldots,b_{2n-1}$
from the recorded blocks. Starting at $R_0=0$, compute

$$
 R_{i+1}=3^{b_i}R_i+2^i b_i,\qquad m_0=(4^n h_0-R_{2n})/D.
$$

Check integrality and range. Advance from this middle to the next
encounter, then replay the actual test and both moves at that start.

## Computation through 20 odd inputs

Run these commands from the repository root.

~~~sh
c++ -O3 -std=c++17 claude/machines/switch_fixed_odd.cpp -o /tmp/fixedodd
/tmp/fixedodd 20 > /tmp/fixedodd.txt
python3 -B claude/machines/audit_fixed_odd.py < /tmp/fixedodd.txt
~~~

The [search](../claude/machines/switch_fixed_odd.cpp) uses signed
64-bit integers and caps $S$ at 24, for which $D<2^{39}$ and all
intermediate quantities are below $100D$. The [replay](../claude/machines/audit_fixed_odd.py)
uses arbitrary precision. At $S\le20$ all six candidates passed.

| Move | $S$ | $k$ | $h_0$ | Encounter | Other child passes |
|---|---:|---:|---:|---:|---|
| A | 5 | 29 | 62 | 11046598 | no |
| A | 5 | 37 | 62 | 2826854086 | no |
| A | 14 | 47 | 1204172 | 992166943894 | no |
| A | 20 | 67 | 889191368 | 2961864581021047958 | yes |
| B | 19 | 69 | 272429903 | 46121070723117701511 | no |
| B | 20 | 61 | 21164807 | 4665494559335111 | no |

The first two rows share $S,h_0$ and the move. Thus this middle-based
description does **not** determine the width from those three data.
The branching in the A search matters.

At width 67 the [kernel-checked witness](../lean/SmallMachineAffineExample.lean) shows that the [half-bound policy](switch-odd-upper.md) picks A
since the A child has score 20 below 33. That move fixes the input
in 68 ticks. The B child, 11845674966493524422, passes the test
but both of its children fail. Thus the half-bound policy can cycle
even with every unused immediate branch passing. None of the six
fixed points can belong to a trap.
