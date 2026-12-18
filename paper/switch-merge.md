# When two histories cannot meet after the same four pairs

In the [controlled low graph](switch-encounters.md), a pair reads the
parities of its first and middle inputs. The first tick has one control
bit. The second has none. Each tick is reduced modulo $Q=2^k$.

**Theorem ([Lean](../lean/SmallMachineMerge.lean), `noFour`).** For every
$k\equiv12\pmod{18}$, the two patterns

$$
01\quad01\quad01\quad01\quad00,\qquad
01\quad01\quad01\quad01\quad01
$$

cannot end at the same residue. Read the pairs from left to right.
The two initial residues may differ and each history chooses its own
controls. The result also applies to longer histories with these endings.

At $k=16$ both patterns can end at 20. The successive residues at pair
boundaries are shown below. The controls are in time order.

| Final pair | Controls | Residues |
|---|---|---|
| 00 | 10100 | 60930, 29314, 21986, 106, 80, 20 |
| 01 | 00100 | 38914, 29186, 21890, 34, 26, 20 |

Lean checks this example in `example16`. All first inputs here are even,
so the guard never forces a control.

## The odd-width version follows by moving one bit

At width $k+1$ rotate the blocks one tick. Read an even middle $m$
and the next pair start $T(m)=m/2$. The next control gives a new
middle $m'$ modulo $2Q$. Write $m=u+bQ$ with $0\le u<Q$ and $b$
its high bit. Then

$$
 T(m)=u/2+bQ/2,\qquad m'\bmod Q=T(u/2+bQ/2)\bmod Q.
$$

This is exactly a pair at width $k$ starting from $u$ with control
$b$. The two input parities agree with those of the rotated block.
The new control contributes a multiple of $Q$, so it does not
affect the projection.

Conversely, take a pair at width $k$ with even first input $u$ and
control $b$. Start its rotated lift at $m=u+bQ$. The new control
can choose either lift of the given endpoint, since $m/2<Q$ is
free of the guard at modulus $2Q$. This works backwards along any
finite history of such pairs with a prescribed lift of its endpoint.

Consequently the same forbidden endings apply at widths congruent
to **13 modulo 18** when read in these rotated blocks. Lean checks
both directions in `project` and `lift` and the odd-width exclusion
in `noFourOdd`. The projection applies across even middles. An odd
middle breaks this argument.

## How the final pair exposes the width

Write $z=x-2$ at a pair start and $z'=x'-2$ at the end. A pair
of type 01 has an odd middle, so

$$
4z'=3z+\delta Q,\qquad \delta\in\{-1,0,3\}.
$$

The three possibilities correspond to a one on the control with a
second-tick wrap, a zero on the control, or a one without a wrap.
For 00 the even middle gives

$$
4z'=z-6+aQ,\qquad a\in\{0,1\}.
$$

Fix a common endpoint $y$ and call the arms 0 and 1 according to
their final middle parity. Let $z_{i,0}$ be the centered input of
that final pair on arm $i$. Let $z_{i,j}$ be the centered input
$j$ pairs further back. Assume $\ell\ge 1$ pairs of type 01 on
both arms immediately before the last pair.

The last 00 forces $y<Q/2$. Thus the last 01 cannot use $\delta=3$.
Set $A_0=a$ for the final 00 and $B_0=\delta\in\{-1,0\}$ for the
final 01. Going backwards through the shared pair types, use each
arm's own correction $d_i\in\{-1,0,3\}$ in the recurrence

$$
 A_{j+1}=4A_j+3^j d_0,\qquad
 B_{j+1}=4B_j+3^{j+1}d_1.
$$

Put $J_j=4^{j+1}(y-2)/Q$ and $\varepsilon_j=6\cdot4^j/Q$. Substitution
in the pair laws, first at the last pair and then inductively, gives

$$
 3^j z_{0,j}/Q=J_j+\varepsilon_j-A_j,\qquad
 3^{j+1}z_{1,j}/Q=J_j-B_j. \tag{1}
$$

Only the 00 arm has the extra term. Dropping it would lose the
dependence on the width. Subtraction gives the integer identity

$$
 3^j(z_{0,j}-3z_{1,j})=6\cdot 4^j-(A_j-B_j)Q. \tag{2}
$$

For $Q\equiv19\pmod{27}$ and $Q\ge4096$, the following list of
possibilities for $D_j=A_j-B_j$ suffices.

| $j$ | Possible $D_j$ after the modular and size tests |
|---|---|
| 0 | 0, 1, 2 |
| 1 | 0, 3, 6 |
| 2 | −3, 6, 24 |
| 3 | −21, 6 |

To check a row, take $4D_j+3^j(d_0-3d_1)$ from the preceding row,
require divisibility of the right side of (2) by $3^{j+1}$ at the
new index, and use $-2\le z<Q$. At index 4 the only remaining
transition is from $D_3=-21$ with $d_0=d_1=-1$. Then (2) gives
$27(z_{0,3}-3z_{1,3})=384+21Q$, so $z_{0,3}>Q/2$. But $d_0=-1$
requires $4z_{0,3}=3z_{0,4}-Q<2Q$, a contradiction.

Lean checks the corresponding integer equalities by linear arithmetic,
including their derivation from the actual controlled pairs. The lemma
`forbid` works for every even modulus at least 4096 and congruent to
19 modulo 27. For the stated widths use $2^{12}\equiv19$ and
$2^{18}\equiv1\pmod{27}$.

## A test for any length of the common 01 run

Assume even $k\ge 2\ell+4$. For $j\le\ell$ we have
$0<\varepsilon_j<1$. Also $0\le z_{i,j}<Q$. In fact every input
of a 01 pair equals 2 modulo 4. The last 00 input is positive
because it follows a 01 pair, whose output is 1 or 2 modulo 3
since $Q\equiv1\pmod3$. Being even, it too is at least 2.

Keep two intervals with integer endpoints, intersecting all restrictions
from (1) so far. At level zero they are $[A_0,A_0+1)$ for
$J_0+\varepsilon_0$ and $[B_0,B_0+3)$ for $J_0$. Before each next
intersection multiply both intervals by four. At level $j$ intersect
them respectively with

$$
[A_j,A_j+3^j),\qquad [B_j,B_j+3^{j+1}).
$$

Call the resulting nonempty intervals $[l_A,h_A)$ and $[l_B,h_B)$.
A common $J_j$ is possible only if $l_A\le h_B$ and $l_B<h_A$.
The asymmetric test follows by subtracting $\varepsilon_j$ from the
first interval. The endpoints are integers, so the precise value of
this number between zero and one does not matter.

For $j\ge2$ the surviving corrections must satisfy

$$
 Q^{-1}\equiv \frac{A_j-B_j}{3}(2\cdot4^j)^{-1}\pmod{3^{j-1}}.
$$

The right side must be integral and 1 modulo 3. The powers of 4
run through all $3^{j-2}$ such classes since 4 has order $3^{j-2}$
modulo $3^{j-1}$, by repeated cubing. Hence each possible inverse
specifies one even width class modulo $2\cdot3^{j-2}$.

The [integer enumeration](../claude/machines/switch_merge.py) gives
the following **upper bounds**, computed outside Lean. Retaining
a class leaves existence undecided.

| Shared 01 pairs | Classes retained at most | Total even classes |
|---|---:|---:|
| 4 | 8 | 9 |
| 6 | 70 | 81 |
| 8 | 521 | 729 |
| 10 | 3,858 | 6,561 |
| 12 | 28,295 | 59,049 |

For rotated blocks at the next width, the same counts apply with
each class shifted up by one.

Run `python3 -B claude/machines/switch_merge.py --depth 12` from the
repository root. The script also checks widths 12 and 16 by direct
iteration over the possible inputs and controls.

These exclusions concern a particular way two paths can meet.
[Two returning loops](switch-two-loops.md) can reach their common
state with different earlier pair patterns, or with identical final
pairs. We have no argument forcing the prohibited configuration.
