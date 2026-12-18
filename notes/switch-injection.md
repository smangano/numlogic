# A tradeoff between odd inputs and positive control terms

**Paper argument.** Consider any periodic sequence of passing
[encounter moves](switch-return-words.md) at width $k\ge5$, with
$Q=2^k$ and $r=\lfloor k/2\rfloor$. The sequence can repeat one
move or mix the two. In move $j$ let

* $p_j$ be the number of ticks and $C_j$ the number of odd inputs,
* $U_j$ count the pairs with a **positive** net coefficient of $Q$.

Here the coefficient refers to one pair before composition. With
input $x$, middle $m$, output $x'$, input parities $p,q$, wire $a$,
and the two wrap indicators $c,w$, the pair equation is

$$
4x'=3^{p+q}x+3^q p+2q+Q\kappa,\qquad
\kappa=3^q(a-2c)-4w.
$$

Thus $\kappa>0$ exactly when $a=1$ and neither tick wraps.

**Theorem.** Reading indices cyclically, put $D_j=C_j+C_{j+1}$. Then

$$
2^{p_j}\le 512\cdot 3^{D_j}\,
                  (65\cdot 3^{D_j})^{U_j}. \tag{1}
$$

Writing bars for averages **per move** gives

$$
(1+\bar U)(9+2\bar C\log_2 3)\ge k-2.
$$

Indeed (1) gives $1+U_j\ge(k-2)/(9+D_j\log_2 3)$.
Average and use convexity of the reciprocal. In particular, at least
one of $\bar U$ and $\bar C$ is of order $\sqrt{k}$ or larger.
If $\bar C$ is small relative to $k$, many positive wire terms are
necessary. The argument gives no comparable upper bound on their
number.

The [signed sum over a whole word](switch-compensation.md) can be
positive even with many negative pair terms. Here $U_j$ counts
individual positive terms before they are combined.

**Lean scope.** [SmallMachineInjection](../lean/SmallMachineInjection.lean)
proves (2) and the multiplication leading to (1) given the local
parity and size bounds. In the formal pair bound, the coefficient
is $\max(\kappa,0)$, so discarding a negative term gives an upper
bound. Applying those hypotheses at the required rotations of an
actual cycle and averaging remain paper arguments. Run
`python3 -B claude/machines/audit_compensation.py` to audit the lemmas.

## A lower bound at a positive wire

All first $k$ input parities from an actual tick are those of ordinary
shortcut Collatz $T$ from its residue. Each wire and reduction changes
the state by a multiple of $Q/2$, and every later tick loses at most
one power of two of agreement. The following properties hold cyclically
by the [encounter pattern](switch-encounters.md).

* At even width, $p=1$ only at pair 1 of each move, counting from
  zero. These markers are $r$ or $r-1$ pairs apart. Each marker
  follows a pair with $q=1$.
* At odd width, $q=1$ only at pair 0 of each move. These markers
  are $r+1$ or $r$ pairs apart. Each is followed by a pair with
  $p=1$. Immediately after the marker in an A move the control is
  forced and the first tick wraps.

In particular every pair start is at least 3. A start of zero has
no marker in its first $r$ pairs. At even width this is impossible.
At odd width the only position missing a marker in its first $r$
pairs is immediately after a marker on A, where the start is forced
and at least $(2Q-1)/3$. For starts 1 and 2 the ordinary parity word
alternates, giving either no markers or a marker in every pair.
Consecutive markers are impossible at these widths.

We first give an ordinary calculation. Take $r$ ordinary pairs
beginning at $u$, and let $t$ count their odd inputs. Suppose exactly
one pair has odd first input. Suppose also that this exceptional
input either has odd successor or follows an odd input within the
block. If $h=T^{2r}(u)$ is odd then

$$
u\ge \frac{3\cdot4^r}{16\cdot3^t}. \tag{2}
$$

Write $h=3^t u/4^r+\delta$. The constant starts at zero and a pair
updates it to $(3^{p+q}\delta+3^q p+2q)/4$. Pairs with $p=0$ preserve
$0\le\delta\le2$. The exceptional pair raises the upper bound to
$23/4$. If its successor is odd and there is at least one further
pair, the final constant is at most $77/16$. The exceptional pair
ends at $2\bmod3$, and all later pairs preserve this residue.
Hence odd $h$ is at least 5, and $h-\delta\ge3/16$. If that same
exceptional pair is last, its input is at least 3 and $h\ge8$.

If the exceptional input has even successor, the constant immediately
after its pair is at most $7/4$. A later pair with odd second input
gives final $h\equiv2\bmod3$ and $\delta\le2$. If the remaining pairs
are all 00 and there is at least one, then $\delta\le7/16$.
If there are no more pairs, the exceptional input is odd and
$2\bmod3$ by the preceding odd tick, so it is at least 5 and $h\ge4$.
This proves (2) in all cases.

We claim that for every pair start $x$ contributing to $U_j$,

$$
x-2\ge Q/(64\cdot3^{D_j}). \tag{3}
$$

A related bound applies to the encounter $y$ at the end of move $j$,

$$
y-2\ge Q/(64\cdot3^{C_{j+1}+1}). \tag{4}
$$

At any passing encounter $z$, if $T^k(z)$ is even, the ordinary
control is zero. Its successor must be forced and is at most $4z$
since $T(v)\le2v$. Hence $z\ge(2Q-1)/12\ge Q/8$. This handles
the changed first wire on B whenever it contributes to $U_j$, as
well as (4) in this case.

At even width, any start with $p=0$ has exactly one marker in its
next $r$ pairs. There cannot be two since their minimum separation
is $r-1$ and the first position is unmarked. The exceptional pair
follows an odd middle within this block. Away from the changed
first wire, a positive coefficient requires ordinary wire 1 and
thus odd $T^k(x)$. Apply (2) with $u=x$. The block is contained
in moves $j,j+1$ since at least two ticks remain in move $j$ and
the next move consumes at least $k-2$. For (4), at a new encounter
this block contains at most $C_{j+1}+1$ odds. The short move
leaves two ticks of the next encounter, of parities 01.

An even-width start with $p=1$ can contribute positively only on B,
as the A marker is forced and wraps. Let $z$ be its preceding
encounter in the same move. If $T^k(z)$ is odd, B takes wire zero,
so $x=(3z+2)/4$ and (2) for $z$ supplies the bound. Otherwise the
ordinary successor $Y=(3z+2)/4$ is forced and B gives
$x=Y-Q/4\ge(5Q-4)/12$. This treats the case where a block starting at
the marker itself could contain two markers.

At odd width start the ordinary calculation one tick later, at
$u=T(x)$, with $4^r=Q/2$. It reads the shifted pairs
$(q_i,p_{i+1})$. Among the $r$ middle positions there is exactly
one marker, except immediately after a marker on A, where there is
no positive coefficient. The exceptional input has odd successor.
For a positive coefficient away from the changed first wire,
$T^{2r}(u)=T^k(x)$ is odd. Apply (2) and $u\le2x$. Again the block
is contained in moves $j,j+1$, since at least one tick remains
after shifting and the next move consumes at least $k-1$. Starting
at a new encounter for (4), the shifted block counts at most
$C_{j+1}+1$ odds, including at most one tick of the next move.

Finally $x-2\ge x/3$ at every pair start. Combining this with the
bounds above gives (3) and (4).

## Multiplying the inequalities

Recenter the pair equation at 2. The constants in
$4(x'-2)=3^{p+q}(x-2)+E_{pq}+Q\kappa$ are

| $pq$ | 00 | 01 | 10 | 11 |
|---|---:|---:|---:|---:|
| $E_{pq}$ | −6 | 0 | −1 | 15 |

Only 11 needs an extra factor, at most $1+15/9=8/3$ since $x-2\ge1$.
There is at most one such pair per move at either width parity.
When $\kappa>0$, its extra factor is at most
$1+Q/(x-2)\le65\cdot3^{D_j}$ by (3). Multiplying over move $j$,
and calling its start $z$ and end $y$, yields

$$
2^{p_j}(y-2)\le3^{C_j}(8/3)(65\cdot3^{D_j})^{U_j}(z-2).
$$

Substitute (4) and $z-2<Q$ to obtain (1).
