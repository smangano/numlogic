# A return from the fixed points needs many different parity words

This is a paper argument for the [low pair graph](switch-zero.md).
The [home computation](switch-home.md) often uses one extra path, from
2 to 0 at even widths or from 1 to 0 at odd widths. How uniformly can
we choose these paths as the width grows?

Write $k=2r+p\ge5$, with $p=0$ or $1$, and $Q=2^k$. Fix $p$ throughout.
Start at $c=2-p$. The control 0 leaves $c$ fixed. Delete these initial
idle pairs and count from the first control 1. The first $r$ pairs have
a fixed parity pattern. Call the list of input parities **after** those
$r$ pairs the suffix. Each additional pair contributes two bits.

**Theorem.** Let $\ell\ge2$. A single prescribed suffix of any length,
with arbitrary choices of all legal controls, can reach zero at no more
than $2^{\ell-2}$ values of $r$ in any interval of $4^{\ell-1}$
consecutive integers with $r>\ell$. Consequently, on such an interval
of length $X=4^{\ell-1}$,

* any construction working for all the widths requires at least
  $2\sqrt X$ distinct suffixes, even with no bound on their lengths,
* at most $4^{t-1}\sqrt X/2$ of the widths allow a return in at most
  $r+t$ pairs, for any integer $t\ge1$.

For example, take any $1{,}048{,}576=4^{10}$ consecutive values of
$r>11$. At most $8{,}192$ of them allow a path of at most $r+3$ pairs
to zero. The bound allows exceptional widths and arbitrary longer paths.

## The first r controls

Write $T$ for the ordinary shortcut map. In one pair from $x$ the
control $a\in\{0,1\}$ gives the middle value
$M=(T(x)+aQ/2)\bmod Q$, then the next start $T(M)\bmod Q$.
Control 0 is forbidden if $x$ is odd and $3x+1\ge2Q$.

Let $x_i$ be the start after $i$ pairs, with $x_0=c$. For $0\le i\le r$
we have integers $C_i$ with

$$x_i=c+2^p 4^{r-i} C_i,\qquad C_0=0.$$

For $i<r$ the first $i$ controls determine $C_i$ independently of $r$.
Here is the induction, including the reductions modulo $Q$.

* **Even width.** For $i<r$ we have $x_i\equiv2\pmod4$. The middle
  value $x_i/2+a_i Q/2$ is odd and below $Q$. Thus the first $r$ pairs
  read 01. The next start is $(3x_i+2+3a_i Q)/4$ reduced modulo $Q$.
  Substituting gives
  $$C_{i+1}\equiv3 C_i+3a_i4^i\pmod{4^{i+1}}.$$
  For $i+1<r$, the conditions $0\le x_{i+1}<Q$ and
  $4^{r-i-1}\ge4$ select exactly $0\le C_{i+1}<4^{i+1}$.
  At $i+1=r$ only the congruence is needed.
* **Odd width.** The starts stay below $Q/2$ through pair $r$.
  Indeed $x_0=1$, and at $i<r$ we have $x_i\equiv1\pmod4$.
  The middle value is even, so halving gives the next start below $Q/2$.
  These pairs read 10 and their controls are free. Reducing the middle
  value modulo $Q$ before halving amounts to reducing
  $(3x_i+1+a_i Q)/4$ modulo $Q/2$. Hence
  $$C_{i+1}\equiv3 C_i+a_i4^i\pmod{4^{i+1}/2}.$$
  The range of the next start selects $0\le C_{i+1}<4^{i+1}/2$.

In particular $C_1=3$ at even widths and $C_1=1$ at odd widths since
$a_0=1$. Both recurrences keep $C_i$ odd from then on. All $x_i$ for $i<r$
are nonzero by their residues modulo 4. At $i=r$ the value
$x_r=c+2^p C_r$ is odd in both cases. Thus an empty suffix cannot work,
and every return needs at least $r+1$ pairs. At odd widths we even have
$x_r\equiv3\pmod4$.

For $2\le\ell<r$ there are at most $2^{\ell-1}$ choices of $C_\ell$,
since only the last $\ell-1$ controls in this prefix can vary. For
$i\ge\ell$ each recurrence reduces to $C_{i+1}\equiv3C_i\pmod{4^\ell}$
as long as $i<r$. Thus

$$C_r\equiv3^{r-\ell}C_\ell\pmod{4^\ell}.$$

## Why one suffix leaves few possible widths

Take any suffix with $s$ odd inputs. Its ordinary affine constant $B$
is obtained by starting at 0 and, at tick $j$ numbered from 0, leaving
the constant unchanged on an even tick or replacing it by $3B+2^j$
on an odd tick. After clearing the divisions in every tick, the controls
and wraps contribute only multiples of $Q$. Arrival at zero therefore
requires

$$3^s x_r+B\equiv0\pmod Q.$$

In particular $H=(3^s c+B)/2^p$ is integral for every successful suffix.
It depends only on the suffix and $p$. Substitution and division by
$2^p$ give

$$H+3^{s+r-\ell} C_\ell\equiv0\pmod{4^\ell}.$$

One more control is already determined. Modulo 8 the last congruence
reads $H+3^{s+r-2} C_2\equiv0$, since all terms added to $3C_i$ from
$i=2$ onward are divisible by 8. For the two choices of $a_1$,
$C_2$ modulo 8 is either 1 or 5 at even widths and either 3 or 7
at odd widths. Multiplication by a power of 3 leaves the sets
$\{1,3\}$ and $\{5,7\}$ invariant modulo 8. Thus at most one choice of
$a_1$ can work for the fixed suffix, leaving at most $2^{\ell-2}$
candidates for $C_\ell$.

Each candidate $C_\ell$ is odd and hence invertible. For that candidate
the congruence admits at most one class of $r$ modulo $4^{\ell-1}$.
Indeed 3 has exactly this order modulo $4^\ell$. To check the order,
$3^2-1=8$, and each squaring from there increases the exponent of two
in the difference from 1 by exactly one, since the other factor is 2
modulo 4. An odd power does not change this exponent and odd powers of
3 are 3 modulo 4. Thus the $2^{\ell-2}$ candidates give the claimed
bound in any full interval of residues. This argument uses the first
controls of the path and the entire parity suffix at once.

For the length bound, pad shorter successes with control 0 at zero to
reach exactly $r+t$ pairs. At even widths the first suffix input is
odd, and the final middle value must be even. Otherwise $3M+1=2Q$,
impossible because $Q\equiv1\pmod3$. At odd widths the first two
suffix bits are 11 since $x_r\equiv3\pmod4$ and $4\mid Q$. Thus at
least two bits are specified in each case, giving at most $4^{t-1}$
suffixes. Summing the preceding bound proves the theorem.

## Consequences and limits

For arbitrary $X\ge2$, take $\ell=1+\lceil\log_4 X\rceil$. Any interval
of $X$ consecutive valid $r$ includes at most $\ell$ exceptions with
$r\le\ell$. For the rest the same counting argument gives at most
$4^{t-1}\sqrt X$ short returns. In particular, for every fixed
$0<\varepsilon<1/4$, the widths admitting a return in at most

$$r+(1/4-\varepsilon)\log_2 r$$

pairs have natural density zero. Apply the bound through $X$ with
$t=\lfloor(1/4-\varepsilon)\log_2 X\rfloor$ for large $X$ and divide
by $X$. The proportion is $O(X^{-2\varepsilon}+\log X/X)$.

This concerns the two fixed starts only. It does not preclude an
all-width construction with longer paths. A rule that outputs the
controls could also generate many different parity suffixes. The
theorem constrains the required diversity of those suffixes.
