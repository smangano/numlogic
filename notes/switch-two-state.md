# Following two return moves through different encounters

A **recurrent class** here is a nonempty set of passing encounters,
closed under both [return moves](switch-return-words.md), in which
each state can reach every other. The
[one-state calculation](switch-common.md) compared two periodic
lookaheads returning to the same state. In a larger class, a lookahead
advances into the **target row**, which may have a different odd count.
The change in scale can be computed one column at a time.

**Exhaustive computation outside Lean.** At every width $k\ge5$,
a two-state recurrent class must have $S_0+S_1\ge37$, where $S_j$
counts the odd ticks of B using the block convention below. In
particular some state must have at least 19 such ticks. The closed-class search
allows the two moves to exchange the states, to have different
fixed points, or to share a target. It covers all six possible
transition diagrams up to renaming the states.

**Allowing the fourth edge to leave.** Suppose two passing loops
begin at $X_0$ with opposite moves, and together use exactly two
distinct states. Then $S_0+S_1\ge27$. Some first move reaches $X_1$,
and at least one edge from $X_1$ must lead back to $X_0$. The
second computation requires only these three edges. The unused
fourth edge can lead anywhere and can fail its test.

In either result, any two-move cycle visiting both states has at
least the displayed number of **actual odd ticks**. Rotating the
two moves by one tick when necessary preserves the total, and
each A move only adds a nonnegative term to its row's shared count.
The width estimate below applies to individual passing cycles
of arbitrary length.

## Blocks and the moving count

Put $Q=2^k$ and $n=\lfloor(k-1)/2\rfloor$. B uses $n$ pairs, A uses
$n+1$. Write $\alpha(j),\beta(j)$ for the targets of A and B at
state $X_j$. Both lookaheads use the ordinary shortcut map $T$.

* At even width a block starts at a pair start. Its parities are
  $p,q$ with $p=[i=1]$ in column $i$ and $q=1$ in column zero.
  The A and B trajectories share the first $n$ blocks of **parities**.
  The extra A block has parities $0,e_j$. Here $e_j$ is the first
  middle parity of the B target. It equals 1 whenever the target
  passes, but can also be zero on an unused edge.
* At odd width use [rotated blocks](switch-fixed-odd.md). Start
  at a middle and read the next pair start. The parities are $q,p$
  with $q=[i=0]$ and $p=1$ in column zero. The two trajectories
  again share the first $n$ blocks of parities. The last such $p$
  is the parity of $X_{\beta(j)}$. The extra A block reads
  $0,X_{\alpha(j)}\bmod2$.

These agreements follow from the delay of a control through the
first $k$ ordinary input parities from a pair start. In particular
at odd width the A and B next starts at tick $k-1$ have the same
parity, even though only B has reached its target. Starting at a
middle, a first correction is a multiple of $Q$ and a second one
is a multiple of $Q/2$. This gives agreement through offset $k$.

Let $S_j$ count the odd inputs of the $n$ shared blocks. At odd
width this counts from the first B middle through its terminal
start. It equals the unrotated B cost plus
$(X_{\beta(j)}\bmod2)-(X_j\bmod2)$. At odd width set
$e_j=X_{\alpha(j)}\bmod2$. In both conventions the A count is
$S_j+e_j$. An unused edge still has an actual target encounter
and contributes to the definition of these counts, although we
do not track the target itself.

In column $i$ with $0\le i<n$, let $u_j$ be the odd count already read in row $j$,
and $l_j=S_j-u_j$. Follow the A trajectory with an ordinary
lookahead $x_j$ of $2n+2$ ticks and the B trajectory with $y_j$
of $2n$ ticks. At a middle use the middle belonging to that move.
For either edge required in the diagram, the corresponding
window contains the following number of odd inputs.

$$
s_{A,j}=l_j+e_j+u_{\alpha(j)},\qquad
s_{B,j}=l_j+u_{\beta(j)}.
$$

Indeed the window has a suffix of the present row and the first
$i$ blocks of its target. A also has the extra block. At even
width use $d_j=q$ as the variable column digit and at odd width
use $d_j=p$. The new exponents after this column are obtained by
adding $d_{\alpha(j)}-d_j$ and $d_{\beta(j)}-d_j$, respectively.
The fixed digit cancels because its position is the same in
every row. The exponents are at least two. Each window contains
the two compulsory odd ticks, possibly on opposite sides of a
row boundary.

For example, take $\alpha(0)=0$, $\beta(0)=1$ at even width and
$(S_0,S_1)=(9,11)$. If $(u_0,u_1)=(4,2)$ the two exponents at
state zero are 10 and 7. A column with $(d_0,d_1)=(0,1)$ leaves
the first exponent at 10 and raises the second to 8. Treating
both as fixed through the move would use the wrong multiplier.

## The two equations at each state

In a single row abbreviate $A=3^{s_{A,j}}$, $B=3^{s_{B,j}}$,
using $A',B'$ for their values after the column. Put $r_A=d_{\alpha(j)}$
and $r_B=d_{\beta(j)}$. At the new end of each lookahead the next
digit is $r_A$ or $r_B$. Thus two edges entering the same state
must report the same digit. At a state with no incoming B edge
the algorithm tries both possibilities for its digit.

**Initial values.** Set $H_j=y_j(0)$ and $D=3^{S_j}$. Use the initial
intervals from the [joint search](switch-common.md) with $S=S_j$.
The congruences there hold when both targets pass. The following
version handles a missing edge as well.

* At even width put $H_j=2e_j+4u$. The B target is an encounter,
  hence starts even. Its first middle has parity $e_j$.
  Then $x_j(0)=T^2(H_j)=2e_j+3^{e_j}u$ and the ordinary first
  wire is $a_0=u\bmod2$. Write $f$ for the A target's first
  middle parity. Require $e_j=1$ for an active B edge and $f=1$
  for an active A edge. Try either bit on an inactive edge.
  The transported value $v=x_j(0)+a_0\,3^{e_j}D$ is even with
  $T(v)\bmod2=f$. The ordinary successor is forced without a
  wrap, so survival makes $T^2(v)$ even. Therefore
  $v\equiv2f\pmod8$ or equivalently
  $u\equiv 2[e_j\ne f]-a_0D\pmod8$.
  For $S_j\ge3$ the shared prefix has just one odd pair start,
  at column one. Its last odd input must be a middle tick
  followed by whole $00$ blocks, so $H_j\equiv2\pmod3$.
  This argument does not use either target test.
* At odd width the initial A and B middles differ by $\sigma Q/2$
  for $\sigma=1$ in the low range and $-1$ in the high range.
  Transport gives $e_j=T(H_j+\sigma D)\bmod2$ and
  $x_j(0)=T^2(H_j+\sigma D)$. If two A edges enter the same
  state their $e_j$ agree. The initial $H_j$ is odd because the
  B target is an encounter with first middle odd. It is $2\bmod3$
  because the last odd tick in the shared prefix is at a pair start.
  Survival requires $x_j(0)$ even. The first rotated block is $11$,
  so the initial A and B corrections in the joint search give the
  next values and consume two odds. Require the emitted $11$ only
  for an active edge. In particular an unused B target might start
  with $10$, so $H_j\equiv3\pmod4$ need not hold.

**Even widths.** Transport the first correction through the remaining
ticks as in the [even lookahead calculation](switch-fixed.md).
With $h=x_j$ or $y_j$, scale $M=A$ or $4B$, first control $a$
and first wrap $c$, set

$$
v=h+(a-2c)M/3^p,\qquad v\bmod4=p+2r,\qquad h'=T^2(v)-wM'.
$$

Here $r=r_A$ or $r_B$. The residue test reads the **target** block.
The second wrap $w$ is possible only when the **current** $q$ is one.
Its coefficient is the updated scale $M'=A'$ or $4B'$ because this
correction is transported through the whole next window.
For a free tick the A wire is $x_j\bmod2$ and the B wire is
$T^2(y_j)\bmod2$, complemented at column zero. At column one
A has $a=c=1$ and B wraps on its first tick exactly when its
wire is one in the high range. These follow from the same first
two successors used in the joint search.

Allow both second wraps when $q=1$ and retain only
$1\le h'\le M'+5$. The bound follows by expanding the ordinary
affine constant. A block with first parity zero preserves the
bound 2 before the unique odd first parity, which raises the
bound to $23/4$. The remaining blocks preserve the larger bound.
The first corrected value $v$ is positive and at most $2M+5$.

**Odd widths after column zero.** Now $q=0$ and the first tick
of each rotated block cannot wrap. For the A wire $a=x_j\bmod2$
and B wire $b=T^2(y_j)\bmod2$, put

$$
z_A=x_j+(a-2c_A)A/3^p,\qquad z_B=y_j+4(b-2c_B)B/3^p.
$$

Require $z_A\equiv2r_A$ and $z_B\equiv2r_B\pmod4$. In particular
the second digit of $y_j$ already determines $r_B$. Then

$$
x'_j=T^2(z_A),\qquad y'_j=T^2(y_j)+(b-2c_B)B'.
$$

These are the transported equations for positive lookaheads with
bounds $x'_j\le A'/2+6$ and $y'_j\le2B'+6$.
The ordinary B wire applies to continuations. At its final block
the next wire is complemented, so a possible ending is tested
separately before advancing.

A wrap requires $p=1$ and wire one. In that case each lookahead
$h$ is $2\bmod3$ because its last odd tick is a pair start
followed by whole $00$ blocks. The wrap threshold from the joint
calculation compares $x_j-A/3$ or $y_j-4B/3$ with a number in
$(-9/8,23/4)$. Each difference is even and $2\bmod3$.
Hence the only ambiguous value is 2. At A the two signs also give
different residues modulo four. The checker keeps every compatible
sign. This version allows $p\ne r_A$ or $p\ne r_B$.

## How the computation closes a column array

At even width a possible ending has both remaining counts zero.
The next digits must be $e_j$. For an active B edge require
$y_j=H_{\beta(j)}$. For an active A edge the extra pair reads
$0,e_j$, emits $0,e_{\alpha(j)}$ and leads to $x_{\alpha(j)}(0)$.
The pre-update scale is $3^{S_{\alpha(j)}+e_j}$ and the post-update
scale is $3^{S_{\alpha(j)}+e_{\alpha(j)}}$. A second wrap is
allowed only if $e_j=1$. At odd width consider each
column where the remaining counts equal the current digits $p_j$.
Check that the $p_j$ and $e_j$ assign consistent parities to
their active B and A targets. With $u=T^2(y_j)$ require on active B
edges
$H_{\beta(j)}=u,u+3^{S_{\beta(j)}}$ or, when $p_j=1$,
$u-3^{S_{\beta(j)}}$. This allows the complemented final B wire.
On active A edges the corresponding block and the extra block terminate
at $x_{\alpha(j)}(0)$. The extra block reads $0,e_j$ and emits
$0,e_{\alpha(j)}$. The search also tries continuations, since
remaining zero blocks can postpone a return.

Each state contributes **one** initial variable $H_j$. Store the
triples $(H_j,x_j,y_j)$ as arithmetic progressions. After fixing the
column digits, split the progression index by enough binary digits to
fix both wire tests and residues modulo four. At most four subclasses
are needed, as in the joint search. At even width we ensure the
B stride is divisible by 16 before consuming two binary digits,
leaving the next stride divisible by 4 even with the A edge absent.
This is needed because a node reads the two low B digits before
the next split. On each subclass the updates
are affine and nondecreasing. Split or clip the resulting progressions
for the allowed wrap choices and size bounds. Take the Cartesian
product of the resulting lists for the next column. This retains
every possible solution. The relaxed wrap tests may admit extra ones.

The cases below describe the target list in order of source states
$0,1$. In a closed recurrent class each vertex must send at least
one edge to the other. Its choices are to send both, only A, or
only B. The unordered pair of choices gives cases 0 through 5.
For the three required edges there are three choices at vertex
zero and two choices of return edge at vertex one. A dash denotes
an unconstrained target.

| Case | A targets | B targets |
|---:|:---:|:---:|
| 0 | 10 | 10 |
| 1 | 10 | 01 |
| 2 | 01 | 10 |
| 3 | 00 | 10 |
| 4 | 10 | 00 |
| 5 | 00 | 11 |
| 6 | 10 | 1– |
| 7 | 1– | 10 |
| 8 | 00 | 1– |
| 9 | 0– | 10 |
| 10 | 10 | 0– |
| 11 | 1– | 00 |

## A width bound for longer passing cycles

The moving count also gives a paper bound for a cycle of any $d$
passing moves, including a mixture of A and B. Let $C$ count all
its odd ticks, $m=\lfloor C/d\rfloor$, and $R=C-2d$. Let $L$
be least with $4^L>3^m/2+3/2$ and define

$$
F(m)=\min(3^{m-1},2^L+L+1).
$$

Then with $b=2$ at even width and $b=1$ at odd width,

$$
n\le b+R+(R+1)F(m).
$$

To see this, lay out one row for each chosen move, and use only
its own lookahead, of length twice the number of pairs in the move.
At odd widths rotate the entire cycle by one tick. The total count
is unchanged, because one start parity is lost and the next is gained
at each row. For columns $i<n$ each window count is its row cost
minus its own prefix count plus the next row's prefix count.
Consequently the sum of the exponents is **always $C$**.

After the first $b$ columns, at most $R$ columns contain a one in
any row. Consider a run of $H$ simultaneous zero columns. All
window counts stay constant. Choose a row with exponent $s\le m$.
Put $M=3^s$, and let $g$ be its lookahead for an A row or a quarter
of its lookahead for a B row. During this run the B lookahead is
divisible by four by the emitted $00$ test. In either case,

$$
4g_{i+1}=g_i+a_i M
$$

at successive positions of the run. Each $g_i$ is a positive unit
modulo three by the last ordinary odd tick in its window.
The size bounds give $g_i\le M+5$ and, from the second position,
$g_i\le M/2+3/2$. The
[order of four](switch-fixed.md) modulo $M$ is $3^{s-1}$.
If $H$ exceeded this, the positions from the second onward would
include $M-1$ or $M-2$ modulo $M$, impossible for $M\ge9$.

Thus all the residues in the run are distinct. From the second
position onward, whenever $L$ further positions remain in the run,
the next $L$ control bits determine $g_i$ modulo $4^L$, hence
exactly. There are only $2^L$ such strings. This gives
$H\le2^L+L+1$, proving the bound after summing at most $R+1$ runs.

## Eliminating the number of moves from the bound

Here is a stronger consequence when the number of moves is large.
Write $\mu=C/d$ for the average number of odd ticks per move.
Every passing cycle satisfies the explicit inequality

$$
\boxed{n\le b+2(2\mu-3)\,3^{\mu/2}.}
$$

In particular, at width $k\ge16531$ every passing cycle has **more
than ten odd ticks per move on average**, regardless of its length.
For $\mu=10$ the right side is at most $2+34\cdot243=8264$.

The key is to use different stretches of zeros for different rows.
In each column $b\le i<n$, mark row $j$ if its block or the block in
the next row contains a one. There are at most $2R$ marked cells in
total. Between marks in a given row, both its input and its emission
are $00$. The proof above uses only these two facts about the row.
Its exponent $s$ stays constant, and the length of this unmarked
stretch is at most $F(s)$, with $F$ defined above.

Assign weight $1/(F(s)+1)$ to a cell with **entering** exponent $s$.
Group each unmarked stretch with the next marked cell when present.
The exponent at the entrance of that marked cell still agrees with
the stretch. Each group has weight at most one, including consecutive
marks and the possible final stretch. The total weight is at most
$2R+d$.

For $s\ge2$ we have $F(s)+1\le2\sqrt{3^s}$. For $s=2,3,4,5$ the
left side is respectively $4,8,13,22$. For $s\ge6$ use
$2^L\le\sqrt{2\cdot3^s+6}\le(3/2)\sqrt{3^s}$ and
$L+2\le s+2\le\sqrt{3^s}/2$, the latter by induction.
By convexity of $3^{-s/2}$ and conservation of the sum of exponents,
each column has weight at least $d\,3^{-\mu/2}/2$. Comparing the
two bounds on total weight gives the displayed inequality.

This argument works even if the cycle repeats states or always
takes the same move. It supplies explicit constants where the
[differencing bound](switch-differencing.md) is asymptotically
stronger. The required average grows with the width. The available
upper bound on odd ticks grows faster, leaving room for both.

### A sharper calculation for averages up to ten

**Every passing cycle at width $k\ge585$ averages more than ten
odd ticks per move.** This improvement uses a short finite calculation
for the same recurrence, independent of the width or cycle length.

For $s=2,\ldots,21$ put $M=3^s$. Let $U_s$ bound the number of
successive unmarked positions in one row at exponent $s$.
Start with any $g$ in $[1,M+6]$ prime to three. Each transition
$4g'=g+aM$ determines at most one bit $a$. We need one fewer
transition than positions. The following upper bounds suffice.

| $s$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $U_s$ | 3 | 4 | 5 | 11 | 7 | 11 | 11 | 12 | 16 | 15 |

| $s$ | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $U_s$ | 17 | 20 | 23 | 24 | 24 | 25 | 27 | 29 | 31 | 32 |

Take $h$ least with $4^h>M+6$. Any stretch longer than $h$ positions
has $h$ transitions, giving

$$
g\equiv -M\sum_{i=0}^{h-1}a_i4^i\pmod{4^h}.
$$

Each of the $2^h$ choices leaves at most one starting value. Follow
each valid candidate until it stops, keeping $h$ as a bound for
shorter stretches. Run `python3 -B claude/machines/switch_silent.py`
to reproduce the table and compare with direct enumeration of all
initial values through $s=12$.

Give each cell charge $22-s$. Every group from the previous argument
has total charge at most 204, since $(22-s)(U_s+1)\le204$ for every
entry. Exponents of 22 or more contribute nonpositive charge without
any limit on length. Summing, with $w=n-b$, gives

$$
w(22d-C)\le204(2C-3d),\qquad
\mu\ge\frac{22w+612}{w+408}.
$$

At $w\ge290$ this exceeds ten. Width 585 gives $n=292$, and $b\le2$.
[Lean checks the summation and threshold](../lean/SmallMachineSilentCharge.lean)
given the group charges, total cell count, conserved exponents and
group count. The grouping argument is on paper and the enumeration
of starting values is in Python.

## Reproduction

Run from the repository root. The [checker](../claude/machines/switch_two_state.cpp)
uses signed 64-bit arithmetic with overflow traps. It aborts the
entire computation on an unresolved progression at a possible return,
more than four digit subclasses, a B stride not divisible by 4,
an initial array overflow, or recursion beyond 512 columns.
The initial array holds 16 progressions. At odd width there are
two ranges with four residue classes modulo 24 and at most two
subclasses modulo 48 in each. At even width there are at most
two cases per range. No abort occurred. The searches completed
with **empty candidate output** through $S_0+S_1=36$ for cases
0 to 5 and through $S_0+S_1=26$ for cases 6 to 11.

~~~sh
set -e
clang++ -std=c++17 -O3 -Wall -Wextra -ftrapv claude/machines/switch_two_state.cpp -o /tmp/two
/tmp/two 36 0 5 > /tmp/two.out
/tmp/two 26 6 11 > /tmp/fork.out
test ! -s /tmp/two.out
test ! -s /tmp/fork.out
~~~

The positive control uses a separate build. It compares all surviving
states at column four when $S_0=S_1=9$ with an independent
[scalar calculation](../claude/machines/audit_two_state.py). The
scalar code moves the powers of three directly and enumerates
individual initial values. The full multisets agree on 266,122 tuples,
with nonempty results for both width parities in every case.

~~~sh
clang++ -std=c++17 -O3 -ftrapv -DCHECK_PREFIX claude/machines/switch_two_state.cpp -o /tmp/two-prefix
/tmp/two-prefix 18 0 11 > /tmp/two-prefix.txt
python3 -B claude/machines/audit_two_state.py /tmp/two-prefix.txt
~~~
