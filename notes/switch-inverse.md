# Reading a passing return backwards

The [Lean proof](../lean/SmallMachineInverse.lean) gives necessary conditions
on [A and B returns](switch-return-words.md) at every width. At even
widths A's endpoint determines its last pair entrance when both
children pass. At odd widths one extra bit from B suffices to
reconstruct A's last entrance. Two explicit mergers show the limit
of local uniqueness.

Write $Q=2^k$, $k\ge5$. For one pair let $x$ be the entrance, $m$ the
middle, $y$ the output and $a$ its first control. Thus

$$
m=(T(x)+aQ/2)\bmod Q,\qquad y=T(m)\bmod Q.
$$

A high output $y\ge Q/2$ requires $m$ odd and no reduction in the last
tick. An even middle halves below $Q/2$, and an odd middle that wraps
also lands below $Q/2$. Consequently every high output satisfies
$y\equiv2\pmod3$. This applies to the last pair of any nonempty
passing return, at either parity of the width.

## Even widths

Suppose a passing encounter $u$ has **both** next tests passing.
Write $y=A(u)$ and let $x$ be the entrance of A's last pair.
Its two input parities must be $0,1$. The first reads the
zero at offset $k-2$ in the controlled window. The second reads the
parity at offset $k-1$, also the first middle parity of
$B(u)$ by the delay of the controls. That middle is odd because B's
endpoint passes. This argument uses $k\ge8$. At $k=6$ Lean checks
directly that the hypotheses are impossible.

We have $2m=x+aQ$. Without a wrap at the last tick,
$3m+1=2y$ and $y\equiv2\pmod3$. With a wrap,
$3m+1=2y+2Q$, so $y\equiv1\pmod3$ because $Q\equiv1\pmod3$.
In this case $m>Q/2$, forcing $a=1$. These equations give the
complete list of possibilities.

| Residue of $y$ modulo 3 | Required entrance $x$ |
|---|---|
| 0 | Impossible |
| 1 | $(4y+Q-2)/3$, with $y<Q/2$ |
| 2 | $((4y-2)/3)\bmod Q$ |

Thus $x$ is unique. In the middle row if $y\ge Q/8$ then $x\ge Q/2$
by integrality. Applying the high-output test to the preceding pair
gives $x\equiv2\pmod3$, hence **$4y+Q\equiv8\pmod9$**.
The theorem `even_trap` applies this filter to every A edge inside
a [trap](switch-two-loops.md). The argument needs an incoming A edge.

## Odd widths

For $k\ge7$, both moves finish with an even middle and an entrance
$x<Q/2$. The penultimate middle is even by the controlled window,
so it halves to $x$. The final middle of B reads the zero at
offset $k-2$. For A that middle is at offset $k$. The first ordinary
control appends a zero there because the encounter begins free.
At $k=5$ Lean checks that there is no passing encounter.

An even entrance gives $4y=x$ or $4y=x+Q$. An odd entrance gives

$$
4y=3x+1+dQ,\qquad d\in\{-1,0,1\}.
$$

Indeed $3x+1<3Q/2$, so the controlled first tick can wrap at most
once. Since $Q\equiv2\pmod3$, the residue of $y$ determines $d$.
In either parity there is at most one eligible entrance.

| Parity of $x$ | Residue of $y$ modulo 3 | Required range of $y$ | Formula for $x$ |
|---|---|---|---|
| Even | Any | $[0,Q/8)$ or $[Q/4,3Q/8)$ | $4y$ or $4y-Q$, respectively |
| Odd | 0 | $[Q/4,Q/2)$ | $(4y-Q-1)/3$ |
| Odd | 1 | $[0,3Q/8)$ | $(4y-1)/3$ |
| Odd | 2 | $[0,Q/8)$ | $(4y+Q-1)/3$ |

**The two children constrain each other.** For $y=A(u)$ the missing
parity $x\bmod2$ is precisely $B(u)\bmod2$. Both read the input
parity at offset $k-1$ before the differing controls can affect it.
Thus the table gives a unique candidate for $x$ from the two children
together. Lean proves this in `sibling_unique` and `sibling_ranges`.

Ignoring the sibling still gives conditions on every encounter $y$
that admits even one nonempty passing return. Take the last move of
that return. Then $y<Q/2$, with the following extra restrictions.

| Interval for $y/Q$ | Necessary congruence | Further condition for $k\ge9$ |
|---|---|---|
| $[1/8,1/4)$ | $y\equiv1\pmod3$ | If $y/Q<3/16$, then $y\equiv1\pmod9$ |
| $[3/8,1/2)$ | $y\equiv0\pmod3$ | If $y/Q<7/16$, then $4y\equiv Q+4\pmod9$ |

In the two shorter intervals, the forced odd inverse $x$ lies in
$[Q/8,Q/4)$. At $k\ge9$ the preceding pair also satisfies the same
low-entrance and even-middle hypotheses, giving $x\equiv1\pmod3$.
Substituting the two formulas for $x$ gives the last column. See
`odd_return`, `odd_return9` and `recurrent_odd`.

## Where uniqueness stops

At $k=32$ two encounters pass both next tests and have the following
last two pairs on A.

| Start | Penultimate entrance | Last entrance | A endpoint |
|---:|---:|---:|---:|
| 334,612,654 | 4,262,889,032 | 1,065,722,258 | 799,291,694 |
| 299,018,926 | 1,420,963,010 | 1,065,722,258 | 799,291,694 |

The paths first meet just one pair before the end. At $k=27$ the
single encounter $42,202,198$ has $A(u)=B(u)=33,700,102$, again a
passing endpoint. Both shared endpoints fail at least one of their
own child tests. Lean checks all these claims in `merge_A` and
`merge_AB`. These examples rule out extending the uniqueness claim
using only the two immediate tests. They leave open whether such
mergers can occur inside a recurrent trap.
