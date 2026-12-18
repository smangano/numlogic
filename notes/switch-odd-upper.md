# A trap must contain a cycle with at most half its ticks odd

**Every width, proved in Lean.** Suppose an encounter passes every
finite sequence of the two [return moves](switch-return-words.md).
There is a deterministic choice of moves that reaches a nonempty
repeatable walk with $S$ odd inputs in $P$ actual ticks satisfying

$$
2S\le P,\qquad 3^S<2^P.
$$

The walk lies in the same trap. Its weight in the guarded low graph
is $S-P/2\le0$. The conclusion is existential. A trap must withstand
this particular policy because it must withstand *every* policy.

**Almost all widths, paper argument with Lean lemmas.** Outside a set
of $O(X^{0.99})$ exceptional widths up to $X$, the policy can be
chosen to give

$$
\frac{kS}{P}\le\frac{k}{2}-\frac{\log_4 k}{2048}+O(1).
$$

This counts exceptional **widths**. It makes no distribution assumption
about seeds. The constant is conservative and the saving is asymptotic.

These are necessary conditions on a trap in the controlled low graph
of the [carry switch](switch-summary.md). We have neither produced
a trap nor excluded one. The two results use different policies.

## The score and the two moves

Write $Q=2^k$, $k\ge5$, $r=\lfloor k/2\rfloor$, $e=k\bmod 2$.
A tick applies shortcut Collatz $T$, adds $aQ/2$ on the first tick
of a pair, and reduces modulo $Q$. The control $a$ is zero or one,
forced to one at odd $x$ with $3x+1\ge2Q$. The ordinary policy takes
$a=P_k(x)$ when free, where $P_i(x)$ is the parity of $T^i(x)$.
All choices have the same first $k$ input parities.

A passing encounter has $P_1=P_2=1$. In an even width $P_0=0$ and
all later even positions below $k$ except 2 are zero. In an odd width
all odd positions below $k$ except 1 are zero. The guard is off.
Define the score and the number of missing ones by

$$
s(x)=\sum_{i=1}^{k-1}P_i(x),\qquad f(x)=r+1-s(x).
$$

The score excludes the first tick. There are $r-1$ free positions,
starting at 3 for even widths and 4 for odd widths, spaced two apart.
Thus $f$ is exactly the number of zeros in those positions.

A takes $r+e$ ordinary pairs. B flips the first control and takes
$r+e-2$ more ordinary pairs. A trap is a nonempty set of passing
encounters closed under A and B. See the
[all-words equivalence](../lean/SmallMachineReturnWord.lean).

## Recovering the cost of a move

For a move $x\to y$ let $C$ count both first and middle odd inputs,
let $p$ be its length in ticks and put $b_x=x\bmod2$. Counting the
actual inputs gives the following table.

| Width | Move | $p$ | $C$ |
|---|---|---:|---:|
| even | A | $k$ | $s(x)$ |
| even | B | $k-2$ | $s(x)-1$ |
| odd | A | $k+1$ | $s(x)+b_x$ |
| odd | B | $k-1$ | $s(x)+b_x-b_y$ |

A's extra input at odd width is the zero appended by its first
ordinary control. B stops early. The omitted parities are the first
two of its child at even width, namely 0 and 1, or just the first
at odd width. Consequently

$$
2C+2b_y+2r\le p+2b_x+2s(x). \tag{1}
$$

The terms involving the initial bits cancel when added around a
cycle. [Lean](../lean/SmallMachineOddBudget.lean) counts these inputs
directly in the guarded machine and proves the table identities
and inequality in the lemmas for ordinary and shorter moves and
their common accounting rule.

## Why a maximum costs the next move two missing ones

**Lemma ([Lean](../lean/SmallMachineTop.lean)).** At odd width $s(x)\le r$.
At even width, if $s(x)=r+1$ and both children pass, at least one
child has score at most $r-1$.

Here is the arithmetic. Use the [two-branch identities](switch-return-words.md#a-simultaneous-restriction-on-both-returns)
with $z=T(x)\bmod(Q/2)$, $t=T^2(z)$, $4t=9z+5$ and
$H=T^{k-3}(t)$. The number of odd inputs from $t$ through these
$k-3$ ticks is $s(x)-2$, with multiplier $D=3^{s(x)-2}$.
The low range has $3z+1<Q/2$ and $V=H+9D$. The high range has
$9z+5\ge4Q$ and $V=H$. In both cases $V$ is even.

A run of $n$ pairs of type 01 sends $2+4^n j$ to $2+3^n j$.
Conversely any such run starting at a value at least 2 has this
form, since one pair sends $u-2$ to $3(u-2)/4$.

* **Odd width.** Equality $s=r+1$ would require the entire suffix
  from $t$ to have type 01 for $n=r-1$ pairs. Write $R=4^n=Q/8$.
  Then $t=2+Rj$ and $t\equiv2\pmod3$ require $3\mid j$. The bound
  $z<Q/2$ gives $j<9$. In the low range $j<3$, forcing $j=0$,
  inconsistent with $4t=9z+5$. In the high range $j>7$, again
  impossible.
* **Even width, maximal parent.** Put $n=r-2$ and $R=4^n=Q/16$.
  Tick 3 is odd and the remainder consists of $n$ pairs of type 01.
  Hence $3t+1=4+2Rj$ and $H=2+3^n j$. Here $3\mid j$.
  The low range gives $j<9$. Of $0,3,6$, the first is too small,
  the second requires $R\equiv2\pmod3$, and the last makes
  $V=H+9D$ odd. The high range gives $23<j<27$, hence $j=24$.
  Substitution gives $9z+1=64R$, so **$R\equiv1\pmod9$**.
  Also $V=H=2+8D$. The two children read their tick 3 at
  $P_3(2+4D)$ and $P_1(2+5D)$ respectively. These are opposite
  for odd $D$ since $T^2(2+4D)=2+3D$ and the two odd inputs
  $2+3D,2+5D$ differ by 2 modulo 4.
* **Even width, the child with tick 3 zero.** Use $z,t,H,D,V$
  now for this child. If no further one were missing, $t$ would
  be even and $t/2=2+Rj$ with $0\le j<9$. Then
  $9z=11+8Rj$. The parent's congruence forces $j=2$.
  This is in the low range if the child passes. But
  $V=H+9D=2+2\cdot3^n+9\cdot3^n$ is odd, a contradiction.

For example, at width 52, $x=4003199668773774$ has score 27.
Both children pass the next test. A gives $688701161767822$ and B
gives $573715819923014$. Their tick 3 parities are 1 and 0 and
their scores are both 14. The lemma would only require one score
at most 25. This example checks the local conditions of the lemma.
It does not exhibit a trap.

## A policy that proves the half bound

Take A if $s(A(x))<r$, and B otherwise. Put
$u(x)=1$ if $s(x)\ge r$ and zero otherwise. The lemma gives

$$
s(x)+u(y)\le r+u(x).
$$

Indeed a maximal score forces the selected child below $r$.
When the score equals $r$ the inequality holds for either child.
Below $r$ there is room for the next indicator. Combining with (1)
yields a bounded potential $\Phi(x)=2b_x+2u(x)$ with

$$
2C+\Phi(y)\le p+\Phi(x).
$$

Every prefix of complete moves therefore has $2S\le P+4$.
A deterministic policy in a finite trap eventually repeats a state.
The potential cancels around the resulting closed walk, proving
$2S\le P$. Because $P>0$ this gives $3^S<2^P$. The same calculation
on a longer path never needs to know the eventual cycle.

A pointwise decrease of $s$ would be stronger and is false.
At width 54 the score of $17314854067393198$ is 20 and **both**
surviving children have score 21. See the kernel-checked example
in [SmallMachineOddBudget](../lean/SmallMachineOddBudget.lean).

## A stronger bound for most widths

The argument below counts widths admitting a passing triple
$x,A(x),B(x)$ with few missing ones at all three vertices.
First we show that two measurements on short prefixes determine
a long suffix count modulo a large power of four. Then we bound
the number of possible measurements.

### How the two return times reveal an exponent

Fix $d\ge2$ with $2d+2\le k$. Run the first $d$ pairs on both arms,
obtaining residues $y_A,y_B$. Write $n=k-2d$ and
$Z_j=T^n(y_j)$ for $j=A,B$, using ordinary unwrapped ticks here.
The first $n$ input parities on both arms are the remaining parities
of the parent. Let $t$ count their ones.

The first $n$ parities determine the residue modulo $2^n$.
The next parity differs between the arms, because changing the first
control flips the input at absolute time $k$. No later control can
change that input. Thus for a signed **odd** integer $\Delta$,

$$
y_A-y_B=2^n\Delta,\qquad
Z_A-Z_B=3^t\Delta. \tag{2}
$$

The second identity follows by transporting the difference across
the $n$ identical parity decisions. This is the key cancellation.
The starting residue has disappeared.

The first $2d$ parities of each $Z_j$ are the actual inputs at
absolute times $k,\ldots,k+2d-1$. All lie in the first $k$ ticks
from $y_j$. A's child starts at time $k+e$, B's at $k+e-2$.
Thus the first $2d+2$ parities of each child suffice, with at most
one extra bit just before A. The two words determine $Z_A,Z_B$
modulo $4^d$.

For fixed $\Delta$ and these words, (2) determines $t$ modulo
$4^{d-1}$. Indeed 3 has order $4^{d-1}$ modulo $4^d$ for $d\ge2$,
and $\Delta$ is odd. The [Lean proof of the exponent implication](../lean/SmallMachinePowerOrder.lean)
uses repeated squaring. [The comparison of the arms](../lean/SmallMachineForkOrder.lean)
uses the positive gap after sorting the arms. The sign tells us
which word to use first.

### Counting differences on a run of alternating parities

Call a pair **clean** if its actual parities on both paths are 01 at
even width or 10 at odd width. At odd width require also that the
incoming residues are below $Q/2$. This last condition holds from
pair index 2 onward in the initial block, since the preceding middle
tick was even.

**Lemma.** Fix the signed difference of the two incoming residues
divided by $Q$, allowing the individual residues to vary. After $n$
consecutive clean pairs, the number of possible signed differences
divided by $Q$, even over all widths of the same parity, is at most
$$
  (15/4)\rho^n,\qquad \rho=19/5<4.
$$

For each path use a coordinate $0\le u<1$ in which a clean step has
the form
$$
 u'=3u/4+D/2+\epsilon.
$$
The constant $\epsilon$ is the same on both paths. Write $x,m,x'$
for the entrance, middle and exit residues of a pair with control $a$.

* At odd width take $u=2x/Q$. Then
  $m=(3x+1+aQ)/2-wQ$ and $x'=m/2$. Thus
  $u'=2x'/Q$, $\epsilon=1/(2Q)$ and $D=a-2w$.
  Control zero gives $D=0$. Control one gives $D=1$ below
  $u=(2-2/Q)/3$ and $D=-1$ at or above this threshold.
* At even width take $u=m/Q=(x/Q+a)/2$. Then
  $x'=(3m+1)/2-wQ$. Use $u'=(x'/Q+a')/2$ where $a'$ is the
  next control, or a dummy zero on the last step. Thus
  $\epsilon=1/(4Q)$ and $D=a'-w$, with $w=1$ exactly when
  $u\ge(2-1/Q)/3$. The dummy zero merely records the final
  residue in units of $2Q$.

For a fixed signed difference of coordinates, order the two paths
temporarily so that $z=u_1-u_2\ge0$. Each threshold above lies
between $1/3$ and $2/3$. In both cases
$$
 D_1-D_2\in\{-2,-1,0,1\}.
$$
Indeed, a value of 2 would require the larger coordinate below the
threshold and the smaller one above it. If $z\ge2/3$ the coordinates
straddle the threshold, so even 1 is impossible.

The new signed difference in this ordering is
$3z/4+(D_1-D_2)/2$. Call a difference large when its absolute
value is at least $2/3$. A large difference has at most three
successors. Any other difference has at most four, and if it has
four then at least one is large. For $z\le4/9$ use the choice
$-2$, and for $z>4/9$ use $1$. Undoing the temporary ordering
preserves both the count and the absolute values.

Assign weight 4 to large differences and 5 to all others. The sum
of successor weights is at most $15\le4\rho$ for a large difference
and at most $3\cdot5+4=5\rho$ otherwise. The enlarged lists of
possible differences no longer depend on $Q$. The initial coordinate
difference has one possibility at odd width and at most three at
even width because of the initial control difference. The final
coordinate difference determines the desired residue difference.
Iterating the weight estimate gives at most $3\cdot5\rho^n/4$ outputs.

[Lean checks the transitions](../lean/SmallMachineClean.lean) and
[the weighted count](../lean/SmallMachineBranch.lean) in integer units.
For the even case the next first tick is even throughout the prefix
where we use the lemma, including just after the last clean pair.
To put a finite collection of widths into common integer units,
scale both the differences and each modulus by the same factor
within each example to make all moduli equal to the largest one.
The difference recurrence and the sign and size tests are homogeneous.

In particular, for a fixed common parity word of $d$ pairs with
$h$ designated exceptional positions and all other pairs clean, the
number of possible normalized exit differences from a given
normalized entrance difference is at most
$$
  (15/4)^{h+1}\rho^{d-h} 21^h.
$$
Indeed, there are at most $h+1$ clean runs. On each exceptional pair
of parities $p,q$, the two paths obey
$$
 4x'=3^{p+q}x+3^q p+2q+Q\big(3^q(a-2v)-4w\big)
$$
where $v,w$ are the first and second wrap indicators. The first
digit $a-2v$ has at most four values in $\{-2,-1,0,1\}$, so its
difference has at most seven values. The second wrap difference
has at most three. This gives the factor 21 without using the guard
condition. With the guard, $v=1$ requires $a=1$, so the first
digit lies in $\{-1,0,1\}$ and 15 suffices.

### Counting exceptional widths

Take $4^d\le k<4^{d+1}$ with $d\ge2$ and set $b=\lfloor d/1024\rfloor$.
Call a width exceptional if some passing triple has $f\le b$ at
all three vertices. Fix the parity $e$ of the width.

1. For each of the three prefixes of length $2d+2$, there are at
   most $d+1$ free slots besides the optional initial bit.
   The number of triples of prefixes, including the extra bit
   before A, is at most $16N^3$, where
   $N=\sum_{i=0}^b\binom{d+1}{i}$.
2. For fixed parent prefix, designate its first two pairs and each
   later pair missing a free one as exceptional. There are $h\le b+2$
   such pairs among the first $d$. All others are clean. Both paths
   start together, so the preceding lemma bounds the number of
   possible normalized exit differences, hence also of
   $\Delta=4^d(y_A-y_B)/Q$, by
   $(15/4)^{h+1}\rho^{d-h}21^h=O(\rho^d 21^b)$.
3. The remaining odd count is $t=r-d+e-\ell$, where $\ell$ is
   the number of missing ones at offsets $2d$ through $k-1$.
   In particular $0\le\ell\le b$. For each choice of $\ell$,
   the congruence for $t$ fixes $r$ modulo $4^{d-1}$ and hence
   $k$ modulo $2\cdot4^{d-1}$. This leaves at most six widths
   in the interval.

By the binomial theorem,
$N\le(1+1/1024)^{d+1}1024^b$. Therefore the number of exceptional
widths in the interval is

$$
O\big((b+1)N^3\rho^d21^b\big)
=O\big((d+1)3.91^d\big).
$$

The numerical step uses
$\rho(1025/1024)^3(21\cdot1024^3)^{1/1024}<3.91<4^{0.99}$,
checked by integer powers in the [audit](../claude/machines/audit_upper.py). The strict inequalities
absorb the linear factor, and summing the intervals gives
$O(X^{0.99})$ exceptions through $X$.

### Converting the deficit into an actual cycle bound

At a nonexceptional width, each triple has at least one score
at most $m=r-b$. Take A when its score is at most $m$, and B
otherwise. Two consecutive scores cannot both exceed $m$.
Thus over two moves the scores sum to at most $r+1+m$.
Applying (1) around an even-length cycle of $2N$ moves gives

$$
2S\le P+2N(1-b).
$$

One can repeat an odd-length cycle twice. The
[Lean proof](../lean/SmallMachineOddBudget.lean) establishes this implication
for any threshold $m$ satisfying the stated triple condition.
Since $P\le 2N(k+1)$, for $b\ge1$ we have
$kS/P\le k/2-(b-1)k/(2(k+1))$. This proves the claimed logarithmic
saving. With our constants it first improves on the half bound
when $d\ge2048$, far beyond the computational examples.

## Where the argument stops

The [previous lower bound](switch-differencing.md) applies to the
same periodic walk, so for every sufficiently large width admitting
a trap there must be a walk with

$$
(1-o(1))\log_3 k\,\log_2\log_3 k
\ \le\ \frac{kS}{P}\ \le\ \frac{k}{2}.
$$

Even the improvement for most widths leaves a linear gap.
The factor $3^S/2^P$ is the slope with the parity decisions,
controls and wraps held fixed. A slope below one still permits a
fixed point of an affine map with nonzero constant term. The
control additions and modular reductions contribute to that term.
The conclusion therefore does not prove escape or settle ordinary
Collatz.

## Checks and scope of verification

Run the following from the repository root.

~~~sh
python3 -B claude/machines/audit_upper.py
~~~

The audit rebuilds the Lean modules in an empty directory, checks
the axioms of 45 declarations, and independently replays both arms
for all 88 passing encounters at widths 5–17 and for selected
larger examples. It also checks the numerical growth inequalities.
The all-width result is in Lean. See [the half bound, multiplier and reachability theorems](../lean/SmallMachineOddBudget.lean#L308).
For the density result the passage from the individual lemmas to
the count of widths and the asymptotic estimates are paper arguments.
