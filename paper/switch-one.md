# One extra slot suffices to leave at most one odd input

This is a computer-assisted improvement to the [home test](switch-home.md).
The unrestricted rotation and packing arguments are in Lean. Their use
under a cap is justified below. The exclusion of a packed pair of ones
uses [an exact Python checker](../claude/machines/switch_one.py) outside
Lean.

Fix $k\ge5$, $Q=2^k$ and $r=\lfloor k/2\rfloor$. Write $P_j(x)$ for
the parity after $j$ ordinary shortcut Collatz ticks from $x$, with
$P_0(x)=x\bmod 2$. Put $G(x)=1$ when $x$ is odd and $3x+1\ge2Q$, and
zero otherwise. Let $F(x)$ count the ones in the following window.

| Width | Window |
|---|---|
| $2r$ | $P_0,P_2,\ldots,P_{2r-2}$ |
| $2r+1$ | $G,P_1,P_3,\ldots,P_{2r-1}$ |

**Theorem.** From any start with $F=f\ge2$ there is a legal path to a
vertex with $F\le1$ on which $F$ never exceeds $f+1$. The allowance
of one extra slot is sharp. At [width 22](switch-trap.md) a start with
$F=2$ is trapped at exactly two whenever the cap is two. The cap concerns
window counts. The running credit of a path is a separate quantity.

**Consequence.** Every nonempty forward-closed set has minimum $F$ at
most one. A minimum window can be rotated so that only its first slot
may contain a one. Apply this to the vertices reachable from each start.
Testing whether *all* starts can get to zero now requires testing only the
following starts.

* At even width require $P_2=P_4=\cdots=P_{2r-2}=0$.
* At odd width require $P_1=P_3=\cdots=P_{2r-1}=0$.

This leaves $r+1$ free parity bits at either width, hence at most
$2^{r+1}$ starts by [parity injectivity](../lean/SmallMachineHome.lean).
The earlier bound was $3\cdot2^r$. [SmallMachineThin](../lean/SmallMachineThin.lean)
proves this reduction and the index bound **conditional on** its explicit
hypothesis `One k`. The computer-assisted argument here supplies that
hypothesis outside Lean. The theorem leaves open how to get home from
each remaining start.

## 1. The hypothetical minimum

Fix the start and consider only paths with $F\le f+1$ at all pair
boundaries. Let $m$ be the least $F$ among vertices reachable by such
paths. Suppose $m\ge2$.

Write $p_i,q_i$ for the two actual input parities of pair $i$. The
current control $a_i$ first affects the parity $k$ ticks after the
start of that pair. Denote this delayed parity by $b_i$, and the next
one by $u_i$. A free control can choose either $b_i$. The only forced
control is 1 at $G=1$. The [delay lemma](../lean/SmallMachineStream.lean)
and [window shifts](../lean/SmallMachineReserve.lean) justify these facts.

Choose $b=0$ whenever free. This choice never increases $F$.

* At even width the change in $F$ is $b_i-p_i$. At a minimum,
  $p_i=1$ forces $G=1$. Otherwise the choice would lower the minimum.
  Thus $b_i=p_i$ at a minimum.
* At odd width the change is $(b_i-G_i)+(G_{i+1}-q_i)$. Both terms
  are nonpositive under this choice. Indeed, a forced entrance requires
  an odd previous middle input, since halving an even middle gives a
  value below $Q/2$. At a minimum there is equality term by term.
  Thus $b_i=G_i$ and $G_{i+1}=q_i$.

In both cases the minimum window rotates. Any other legal choice
from a minimum raises $F$ by at most one, so it too is available
under the cap. This is enough to apply the earlier packing argument.

Here are the details of that use of the cap. The exchange of a leading
01 for 10 at [even width](../lean/SmallMachineMinimizeEven.lean) takes a
different first edge, which frees the next entrance. Choosing delayed
zero there removes the extra one, so this two-step detour ends at the
minimum. At [odd width](../lean/SmallMachineMinimize.lean), choosing the
free successor in the exchange already leaves the sum at the minimum.
In both arguments the alternative successor exists because one of
the two controls gives a free successor. Rotations and exchanges thus
take place among minima, with at most one intermediate step at $m+1$.
Minimizing the sum of the positions of the ones packs them at the front.

If there are at least three ones, three successive forced entrances
on the rotating path give a contradiction by the same fork calculation
as in the [earlier proof](switch-home.md). In detail, two consecutive
forced entrances $Y,Z$ satisfy $4Z+3Q=9Y+5$. Two such steps give
$4Y<3Q$. The preceding entrance must be free, by the same equation.
Its alternative control gives the other successor $Y'=Y-Q/4$.
After the exchange, two consecutive forced entrances are still required
after $Y'$, which is impossible by the inequalities in
[`lower` and `branch`](../lean/SmallMachineMinimize.lean). The only
detour used is the exchange just described. This proves $m\le2$
under the cap wherever the original packing results apply, namely
even $k\ge8$ and odd $k\ge5$.

For even $k<20$ and odd $k<12$ the checker now treats every vertex
with $F=2$ directly. It follows edges backward from $F\le1$ inside
$F\le3$ and checks all required vertices are reached. At $k=6$ this
check includes every vertex, since $F\le3$ always. This disposes of
the small widths.

For the remaining widths we have a minimum of two and can start with
a packed window. Follow the rotating path indefinitely. Every $L$ pairs,
where $L=r$ at even width and $L=r+1$ at odd width, there are two
consecutive forced starts $Y,Z$. The deterministic choice on a finite
graph eventually becomes periodic. Retain its periodic part. In this
part every occurrence of the forced doublet has a previous and a next
occurrence. Their residues may differ.

Number the pairs relative to such an occurrence, with $Y,Z$ at
indices 0 and 1. The [consecutive-guard equation](../lean/SmallMachineGuard.lean)
implies

$$
  4Z+3Q=9Y+5,\qquad (2-1/Q)/3\le Y/Q<7/9.
$$

A forced start is odd and requires an odd preceding middle. Hence
$p_0=p_1=q_{-1}=q_0=1$.

## 2. A necessary condition on every capped branch

Examine the $d+2$ pairs from index $-d$ through index 1. We use
$1\le d\le8$ at even widths and $1\le d\le3$ at odd widths.

* At even width $p_{-d},\ldots,p_{-1}$ are all zero. The earlier
  middle parities $q_{-d},\ldots,q_{-2}$ are enumerated. We do not
  need $q_1$.
* At odd width $q_{-d},\ldots,q_{-2}$ and $q_1$ are zero, because
  the flags are periodic and $G_{i+1}=q_i$. Each start at indices
  $-d,\ldots,-1$ is below $Q/2$ because the preceding middle is even.
  Their first parities are enumerated.

This information holds on every branch taken from the start at
$-d$. The $2(d+2)$ actual parities lie in the first $k$ positions
and cannot change. The controls and the forced flags may change.

Make any legal choices through these pairs, keeping $F\le3$.
This is within the original cap since $f\ge2$. The delayed bits $b$
are appended to the window in order. The two original ones have both
left by the end. At odd width the new first flag is zero because
$q_1=0$. Thus the final $F$ is precisely the number of ones in $b$.

We claim at least **two** of those ones have the following match.

* At even width a one of $b$ needs the preceding middle parity to be
  one. This is the **previous** $u$ except for the first $b$.
* At odd width a one of $b$ needs the following first input to be odd.
  This is the **same pair's** $u$.

To see why, resume choosing delayed zero whenever free. At even width
a one with preceding middle parity zero gives a free entrance and $F$
drops by one. At odd width a one followed by an even first input gives
$q_i=1$ and $G_{i+1}=0$, again dropping $F$ by at least one. The shift
identities in section 1 show that there is no intervening increase.
These parities are fixed through the entire test. Even the last
following first input needed at odd width lies within the first $k$
positions of the endpoint. When the first delayed one at even width
is already at the front, its preceding middle is the actual final
middle of the branch. Hence fewer than two matches would force a
vertex below the minimum. This reasoning works also when the branch
ends with three ones.

For the first delayed bit of an even-width branch the checker initially
allows a match whatever its preceding parity. Upon extending the
original path one pair farther to the left, the preceding delayed $u$
becomes known. It repeats the old branch test with this value. This
is valid because the old branching start is reached by the original
rotating edge and that $u$ is fixed before branching there.

## 3. Why finite computation works for unbounded widths

At an individual tick with input $x$ define $h=T^k(x)$ and let $s$
be the number of odd inputs in those $k$ ordinary ticks. Here $T$ is
ordinary shortcut Collatz. Let $p=x\bmod 2$ and use a control $a$.
The new input is $x'=T(x)+(a-2c)Q/2$, where $c$ is the wrap bit. Put

$$
 v=h+3^{s-p}(a-2c),\qquad b=v\bmod 2.
$$

Then $v=T^{k-1}(x')$, the delayed input parity is $b$, and the updated
data are $h'=T(v)$ and $s'=s-p+b$. Indeed, $x'$ and $T(x)$ differ by
a multiple of $2^{k-1}$. For the next $k-1$ ticks their parities agree,
so the difference is multiplied by $3^{s-p}/2^{k-1}$.
[SmallMachineDelayed.update](../lean/SmallMachineDelayed.lean) verifies this
identity, including negative wrap corrections. It puts the term
$2c\cdot3^{s-p}$ on the other side so both sides are natural numbers.

For the second tick, replace $p$ by $q$, use control zero, and let
$w$ be its wrap bit. The second delayed bit is $u$. Thus the checker
can propagate **both** delayed bits on every branch.

At depth $d$ put $N=2d+3$ for even width and $N=2d+4$ for odd width.
Only $h\bmod 2^N$ and $s\bmod 2^{N-2}$ are needed. Each tick consumes
one bit of precision. At even width the last $u$ is unused.
The congruence $3^{2^{N-2}}\equiv1\pmod{2^N}$ follows by squaring,
starting at $N=3$. The checker uses representatives of $s$ beginning
at 64 to allow all subtractions. Computing powers of 3 modulo $2^{20}$
retains every required bit. Applying the shortcut formula to any
integer representative, even a negative one, gives the correct residue
with one less bit of precision.

### Enclosing the normalized input

Let $X=x/Q$ and $e=1/Q\in(0,1/4096]$. For a pair the normalized
middle $M$ and end $D$ obey

$$
 2M=3^pX+pe+a-2c,\qquad 2D=3^q M+qe-2w.
$$

The checker bounds $e$ by the closed interval $[0,1/4096]$ and uses
exact rational endpoints throughout. It splits both wraps into cases
0 and 1 and intersects each new interval with $[0,1]$. A lower endpoint
at least 1 can be discarded since actual normalized inputs are strictly
below 1. Control 0 is tested only when the entire interval permits it.
Control 1 is always tested.

At each step the prefix count of delayed ones is added to the number
of original ones still in the window. At even width the original
ones are at indices 0 and 1. At odd width the two original middle ones
are at $-1,0$, and a possible new flag must be added. The new flag
can only be set after an odd middle, and it is counted whenever the
successor interval allows it. Each tested control must have at least
one possible wrap case either exceeding the cap or passing all further
tests. The overestimates deliberately allow spurious survivors.

### Generating the earlier inputs

At depth one start with the bound on $Y/Q$. At larger depths use the
surviving intervals at the previous depth. Inverting the pair equations
bounds the earlier input via

$$
 3^{p+q}X=4D-3^q(a-2c)+4w-(3^q p+q)e.
$$

The checker enumerates the possible parities and wraps. It sometimes
splits intervals at $1/3$ and $25/27$ to sharpen the bounds. These
splits cover the entire original interval.

At depth one enumerate every residue of $s,h$. The original rotating
path from index $-1$ must have $b=0$. At even width its $u$ is one
because the next occurrence of $Y$ is forced. At each extension by
one pair to the left the original path again has $b=0$. Enumerate both
possibilities for $u$.

If $s_0,h_0$ are the old data at the next pair start, invert the
two tick updates with $b=0$ to obtain

$$
 s=s_0+p+q-u,\qquad
 h=(4h_0-2u)3^{-u}+4w3^{s-p-q}-3^{s-p}(a-2c).
$$

The exponent congruence has four lifts when $N$ increases by two.
The second congruence uniquely determines $h\bmod 2^N$, because
$h_0$ is multiplied by four and 3 is invertible. Hence these extensions
contain every genuine earlier case.

### A check between successive doublets

At even width the original path has delayed $u_i=q_{i+r}$. Thus
the string of $u$ values at $-d,\ldots,-1$ is exactly the string of
$q$ values at the corresponding places of the next doublet. The
checker discards cases lacking a possible predecessor or successor
and repeats until stable. An actual periodic rotation survives every
such deletion, since its two neighbors on that path survive together
with it. This argument needs no estimate on the period of the residues.

## 4. Finite results

Run `python3 -B claude/machines/switch_one.py` from the repository root.

| Width | Depth | Cases | After branching | After checking neighbors |
|---|---:|---:|---:|---:|
| even | 1 | 192 | 2 | 2 |
| even | 2 | 16 | 13 | 9 |
| even | 3 | 124 | 13 | 11 |
| even | 4 | 84 | 8 | 8 |
| even | 5 | 68 | 10 | 6 |
| even | 6 | 84 | 4 | 3 |
| even | 7 | 28 | 1 | 1 |
| even | 8 | 8 | 0 | 0 |
| odd | 1 | 2560 | 8 | — |
| odd | 2 | 192 | 6 | — |
| odd | 3 | 144 | 0 | — |

A hypothetical minimum of two would require a periodic path with no
possible state. This contradiction proves the theorem. The argument
uses the two adjacent forced entrances to bound the starting interval.
It leaves the case of a single remaining one open.


## 5. What would finish the return to zero?

**Open question.** Does every vertex with $F\le1$ have a path to zero
on which $F$ never exceeds two? An affirmative answer, together with
the theorem, would get every vertex home while keeping $F$ at most
$\max(2,F_{\rm initial}+1)$. It would settle the home part of the
[positive-return problem](switch-close.md). One would still need
access to a positive loop from zero to pay for arbitrary losses.

**Finite check.** The answer is yes for $5\le k\le36$.
[The reverse search](../claude/machines/switch_cap.cpp) starts at zero
and follows legal predecessor edges, verifying each proposed edge by
forward replay. It only admits vertices with $F\le2$. To index these
vertices it stores the unconstrained parity bits and the positions
of at most two ones in the other phase. At odd widths the forced flag
is determined by the vertex. The first $k$ parities determine a unique
vertex below $2^k$.

For a separate count of how many vertices are needed, enumerate all
parity words with up to two selected ones. If the odd input positions
in the whole word are $i_0<i_1<\cdots$, the corresponding residue is
$-\sum_j2^{i_j}3^{-j-1}\pmod{2^k}$ by inverting the shortcut steps.
This determines the forced flag too. Compare the counts at $F=0$
and $F=1$ with the backward search. At width 36 all 4,980,736 required
vertices are reached. At width 22 all 24,576 required vertices are
reached, but 33 vertices with $F=2$ cannot get home under this cap.
The [11-cycle](switch-trap.md) explains why testing arbitrary starts
at two would be a stronger, false conjecture.

Run from the repository root.

```sh
c++ -std=c++17 -O3 claude/machines/switch_cap.cpp -o /tmp/switch-cap
/tmp/switch-cap 5 36
python3 -B claude/machines/audit_shared.py
```

The C++ search is separate from the all-width proof. The Python audit
includes an independent test of both delayed bits against ordinary
iteration. Run the finite exclusion in section 4 separately.
