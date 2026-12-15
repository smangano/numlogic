# Can both encounter moves fix the same residue?

A singleton trap in the carry-switch graph is a passing
[encounter](switch-encounters.md) $X$ with $A(X)=B(X)=X$.
The shorter move B changes the first control and takes one fewer pair
than A. Let $S$ count odd inputs among **all** shortcut ticks in B.

**Exhaustive computation outside Lean.** A singleton trap at any width
$k\ge5$ would have **both $S\ge37$ and $k\ge91$**. We use one search
for bounded $S$ at arbitrary widths and a complementary finite search
for high counts. The earlier searches treated fixed points of
the moves separately through 20 odd inputs. Here we exploit simultaneous
return to the same $X$.

The main saving is that **two periods use one search variable**.
Start both moves at $X$. Since each control first affects parity after
$k$ ticks, the input parities in their common prefix agree. A fixed
point of either move has a short description using a value of the
ordinary shortcut iteration $T$ one period ahead. At a common fixed
point the two initial values are related, and at every step two
separate calculations must give the same parity. This lets us test
whole arithmetic progressions of possible initial values together.

## Even widths

Use the notation and [lookahead equations for even widths](switch-fixed.md).
Write $k=2r$, $n=r-1$ and $D=3^S$. The B period has $n$ pairs and
the A period $n+1$. Pair $i$ has parities $p_i,q_i$ in that order.
The first $n$ pairs agree, and the extra A pair has parities $0,1$
because B has returned to $X$ and starts again with those parities.
Thus $S_A=S+1$ and the two scale factors are $A_*=3D$, $B_*=4D$.
In particular $S\le n+1=r$.

Let $H=T^{2n}(X)$ and use $x,y$ for the current A and B lookaheads.
Their initial values satisfy

$$
y_0=H,\qquad H\equiv2\pmod4,\qquad x_0=T^2(H)=(3H+2)/4.
$$

For $S\ge3$ we also have $H\equiv2\pmod3$. The last odd input in B
must be a middle tick, because exactly one pair starts odd, at index 1,
and the first middle is odd. That last odd tick gives residue 2 modulo 3,
and any remaining pairs of two even ticks preserve it.

Put $H=2+4u$. The ordinary first control is $a_0=x_0\bmod2=u\bmod2$.
The survival filter $x_0+a_0A_*\equiv2\pmod8$ gives
$u+a_0D\equiv0\pmod8$. The bounds on $H$ from the even-width search give

| Case | Range | $H$ modulo 32 |
|---|---|---|
| Low, $a_0=1$ | $1\le H\le B_*/3+5$ | $2+4(-D\bmod8)$ |
| High, $a_0=0$ | $8B_*/9-2\le H\le B_*+5$ | $2$ |

The third binary digit of $H$ identifies the case. At pair 1 the
ordinary successor is forced. The alternate successor is below $Q/4$
in the low case and at least $(5Q-4)/12$ in the high case, where
$Q=2^k$. Indeed B changes that successor by $-3Q/4$ or $-Q/4$,
respectively. Hence when the alternate control at pair 1 is one, its
first tick wraps exactly in the high case.

The checker advances the two recurrences together. Put $p=[i=1]$.
At each side with lookahead $h$ and scale $M$, use the control $a$
and first wrap $c$ from the even-width equations and set

$$
v=h+(a-2c)M/3^p.
$$

Both corrected values must have parity $p$ and agree modulo 4, since
the second binary digit gives $q=T(v)\bmod2$. For $q=1$ reduce
$T^2(v)$ by $M$ exactly when it exceeds $M+2$. For $q=0$ keep it
unchanged. Deduct $p+q$ from B's remaining count.

Once that count reaches zero, the next $q=1$ must be the return of B.
Check $y=H$ there and that A's extra pair returns its lookahead to
$x_0$. The B wire is complemented again at its return, but using the
uncomplemented wire still gives the correct $q$ since $4\mid B_*$.
At the scalar stage a zero run longer than $B_*+5$ is rejected by
the stronger proved bound $3^{S-1}$.

## Odd widths

Use the [rotated blocks for odd widths](switch-fixed-odd.md).
Write $k=2r+1$, $n=r$, $D=3^S$. Each block starts at a middle and
reads that middle's parity $q$ and the next pair start's parity $p$.
The first block is $11$. All later blocks have $q=0$. Let $p_0$
denote the parity of the **encounter** $X$, not the next start in
the first block.

The B period has $n$ blocks, so $S\le n+1=r+1$. The last B block
reads $p=p_0$ at its return. A agrees on these $n$ blocks and its
extra block reads $0,p_0$. Thus $S_A=S+p_0$. Let $A_*=3^{S_A}$.

The initial middles satisfy $m_A=m_B+\sigma Q/2$, with $\sigma=1$
in the low case and $-1$ in the high case. Since $Q/2=4^n$, the first
$2n$ ordinary input parities agree. Transport the difference through
these ticks. With $H=T^{2n}(m_B)$ we get

$$
y_0=H,\quad T^{2n}(m_A)=H+\sigma D,\quad
p_0=T(H+\sigma D)\bmod2,\quad x_0=T^2(H+\sigma D).
$$

The expression for $p_0$ follows from the extra A block and the
agreement of ordinary and controlled parities through offset $k$
when starting at a middle. Use the earlier B filters

| Case | Range | $H$ modulo 24 |
|---|---|---|
| Low | $1\le H\le D/3+6$ | $23$ |
| High | $17D/9-1\le H\le2D+6$ | $11$ |

At block zero the A and B corrected lookaheads are

$$
z_A=x_0-A_*/9,\quad v=H-4wD/3,\quad
z_B=v+\sigma (T^2(v)\bmod2)\,4D/9,
$$

where $w=0$ in the low case and 1 in the high case. Both must be
3 modulo 4. Apply $T^2$ to each and deduct two from the count.

For each following shared block $y$ is even and fixes
$p=(y/2)\bmod2$. The A wire is $a=x\bmod2$. Require
$z=x+(a-2c)A_*/3^p\equiv2p\pmod4$, where $c=0$ unless $a=p=1$.
In the exceptional case the two signs differ by 2 modulo 4, so at
most one sign works. The next A value is $T^2(z)$.
For B set $u=T^2(y)$. If continuing, take $a=u\bmod2$ and
$y'=u+(a-2c)D$.

**Wrap test.** When $a=p=1$, the controlled tick starts at $m/2$
and wraps exactly when $3m+2\ge2Q$. Write $h=Lm/Q+\delta$ with
$L=A_*/2$ for A or $2D$ for B. The odd-width bounds give
$0<\delta<23/4$ and $L/Q\le27/16$. The wrap condition becomes

$$
h-2L/3\ \ge\ \delta-2L/(3Q),\qquad
-9/8<\delta-2L/(3Q)<23/4.
$$

* For A, a minus sign requires $x-A_*/3\equiv2\pmod4$, so wrapping
  forces $x-A_*/3\ge2$. A plus sign requires $x-A_*/3\equiv0\pmod4$.
  Without wrapping the only possible positive value is 4. This is
  excluded because $x\equiv2\pmod3$ throughout the period and
  $3\mid A_*/3$. Thus A wraps exactly when $x>A_*/3$.
* For B, $y-4D/3\equiv2\pmod4$. Only the value 2 is ambiguous.
  The checker retains both continuations there.

When the remaining count equals $p$ and $p=p_0$, also allow B to
return. Its next wire is complemented at the encounter. The necessary
test is $H\in\{u,u+D\}$ or $p=1$ and $H=u-D$. Check one extra
A block with $p=p_0$ for return to $x_0$. The scalar checker can
omit the A wrap inequality because this merely admits extra candidates.
Even after a possible return the checker also follows continuations,
since trailing zero blocks may remain.

## Why batching preserves every candidate

A node represents triples

$$
(H,x,y)+j(d_H,d_x,d_y),\qquad 0\le j<N.
$$

At even widths split the indices into residue classes so $x\bmod4$
and $y\bmod8$ are constant. At odd widths split the initial progression
modulo 48 to fix the first block, then split each node by $j\bmod4$.
The initial strides after that first block are
$(48,27\cdot3^{p_0},108)$. In both searches the parity and wire
tests are now constant within each resulting progression. On fixed
parities $T^2$ is affine with slope $3^{p+q}/4$. Its possible wraps
are cuts of an increasing progression by the thresholds above.
Split at all required cuts, including both copies of an ambiguous B
wrap. Thus every surviving triple belongs to a child. Once $N=1$
the checker continues directly.

For example, after the initial even-width splits $d_x$ is odd and
$4\mid d_y$. Of indices $t$ and $t+2$ modulo four, the B wire and
corrected residue modulo four are identical. The A corrected residues
differ by two modulo four. At most one can survive. The odd-width
calculation has the same saving on each side of a fixed A wrap cut.
Cuts can fragment an interval, so this observation alone gives no
worst-case running-time bound.

The simultaneous test needs two returns to the **same starting
state**. The prefix agreement and the arithmetic progression splitting
remain useful for more general path constraints. A trap with several
states can send its two moves to different encounters. In that case
a single initial $H$ need not describe the two return periods, and
the present exclusion does not apply. The [two-loop theorem](switch-two-loops.md)
describes what is still required in this larger case.

## Closing the high-count gap through width 90

The [direct search](../claude-machines/switch_common_dense.cpp) only
needs B to fix the encounter. Let its period in ticks be
$p=k-2+(k\bmod 2)$. A perturbation of the wire after the first
tick cannot alter any input parity at offsets $0,\ldots,k-1$.
Thus a B fixed point has ordinary parity bits
$b_i=b_{i\bmod p}$ for $0\le i<k$. This supplies one or two
extra bits. Inside the period, positions 1 and 2 are odd. The other
positions of the same parity as $k$ are even. This leaves
$f=\lfloor(k-1)/2\rfloor-1$ free positions including position 0
when $k$ is odd.

To test $S\ge37$ we choose at least 35 of these $f$ positions.
For each choice extend to $k$ bits by repetition and reconstruct
the unique residue

$$
X\equiv-\sum_j 2^{i_j}3^{-j-1}\pmod{2^k},
$$

where $i_0<i_1<\cdots$ list the odd positions. This is the
shortcut equation after $k$ steps, divided by its odd multiplier.
The code replays the actual guard, encounter test and B controls.
At each new pair start $z$ on a periodic B path we can stop early if
$T^p(z)\not\equiv z\pmod{2^{k-p}}$. Indeed the first $k-p$
parities repeat at offset $p$ and determine the residue to that
precision. All shortcut computations only use low bits. The unsigned
128-bit calculations retain at least $128-j$ correct low bits after
$j$ steps, more than needed here.

| Widths | Minimum $S$ | Candidates | Pass at entry | Fixed by B | Fixed by both |
|---|---:|---:|---:|---:|---:|
| 5–33 | 2 | 98,300 | 9,785 | 3 | 0 |
| 5–90 | 37 | 447,696,482 | 42,915,945 | 0 | 0 |

The control run recovers the B fixed points at widths 18, 24 and
32. The [audit](../claude-machines/audit_common_dense.py) checks the
binomial count at each width. For every nonempty row with up to
10,000 candidates at one width, it independently solves the affine
equation in Python and checks the passing and fixed-point counts.
The second row together with the simultaneous calculations covers
every possible odd count through width 90.

## Reproduction

Run from the repository root with Clang. Both programs use signed
64-bit arithmetic with overflow traps. An unresolved possible return
while batching aborts the run. The odd program also aborts if a scalar
branch exceeds 500 blocks. Neither condition occurred. These aborts
are execution checks, not mathematical assumptions on period lengths.

~~~sh
set -e
for name in switch_common switch_common_odd
do
    clang++ -std=c++17 -O3 -Wall -Wextra -ftrapv "claude-machines/$name.cpp" -o "/tmp/$name"
    "/tmp/$name" 36 > "/tmp/$name.out"
    test ! -s "/tmp/$name.out"
done
~~~

Both runs completed with empty candidate output. At $S=36$ alone,
the [even search](../claude-machines/switch_common.cpp) visited
89,271,116 nonsingleton nodes and 63,224,272 singleton nodes.
The [odd search](../claude-machines/switch_common_odd.cpp) visited
64,182,352 and 51,222,276 respectively.

As a positive control, use a separate build that prints the states
after four blocks at $S=12$ and stops those branches. Compare the
full list of $(H,x,y,\text{remaining count})$ with an independent
[scalar scan](../claude-machines/audit_common.py) in Python 3.10+.

~~~sh
for name in switch_common switch_common_odd
do
    clang++ -std=c++17 -O3 -ftrapv -DCHECK_PREFIX "claude-machines/$name.cpp" -o "/tmp/$name-check"
    "/tmp/$name-check" 12 > "/tmp/$name-prefix"
done
python3 -B claude-machines/audit_common.py /tmp/switch_common-prefix /tmp/switch_common_odd-prefix
~~~

The two calculations agreed on all 1,229 even-width prefixes and
613 odd-width prefixes. This checks batching on a nonempty test case.
The all-width exclusion through 36 remains a computational result.

For the complementary check use the following commands.

~~~sh
clang++ -std=c++17 -O3 -Wall -Wextra claude-machines/switch_common_dense.cpp -o /tmp/dense
python3 -B claude-machines/audit_common_dense.py /tmp/dense
~~~
