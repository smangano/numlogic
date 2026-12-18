# A subquadratic stopping-time bound for the five-state rule U

**Paper proof.** For a positive input of bit length $n$, let $T$ be the
first time the alternative rule $U$ reaches 1. Then

$$
T \le 4(n-1)^{3/2}+3(n-1)+2.
$$

The [Lean convergence proof](../lean/SmallMachineUConvergence.lean) gives a
quadratic bound. The improvement below and the lower-bound family at
the end are separate mathematical arguments. The subsequent
[literature review](five-state-prior-art.md#the-packed-process-and-its-time-bounds)
shows that Alon, Behajaina and Paran already imply a stronger upper bound
through the packed process. Gao's exact stopping times rule out a
linear worst-case bound. The derivation below is retained for comparison.

## Count pairs of ticks

By the [moving-wire lemma](../lean/SmallMachineUFront.lean), after $n-1$
ticks only even-numbered wires can be lit. At most one wire is gained
per tick, so the top index is then at most $2(n-1)$. Pack wire $2i$
into position $i$ and interpret the packed bits as the coefficients of
a polynomial $P(z)$ over $\mathbb F_2$. Its degree $d_0$ is at most $n-1$.
[Two ticks](../lean/SmallMachineUSparse.lean) preserve this form and act by

$$
G(P)=
\begin{cases}
P/z & P(0)=0,\\
((1+z)P+1)/z & P(0)=1 .
\end{cases}
$$

Call these even and odd steps. Only an even step lowers degree, by one.
The packed word reaches 1 because, while $P$ is odd and different from
1, each odd step reduces the multiplicity of $z$ in $P+1$ by one.
Consequently the path to 1 has exactly $d_0$ even steps. We will bound
the number $b$ of odd steps by $1+2d_0^{3/2}$.

For the odd-step count discard any initial even steps. Write $P$ for
the resulting odd polynomial and $d\le d_0$ for its degree. If $P=1$
then $b=0$. Henceforth $d\ge1$.

## A polynomial recording the even steps

Number the even steps $i=0,\ldots,d-1$, and let $o_i$ be the number
of odd steps before step $i$ in this numbering. The final step must
be even, so $1\le o_0\le\cdots\le o_{d-1}=b$.

Work in the rational function field $\mathbb F_2(z)$ and follow $P+1$. An odd step multiplies it by $(1+z)/z$.
An even step divides it by $z$ and adds $(1+z)/z$. Its final value is
zero. Dividing each added term by the cumulative multiplier through
that step gives

$$
P+1=\sum_{i=0}^{d-1} z^{i+o_i}(1+z)^{1-o_i}.
$$

Set $t=(1+z)/z$, so $z=1/(1+t)$. Define the nondecreasing integers
$a_j=b-o_{d-1-j}$ for $0\le j<d$, and $a_d=b-1$. In particular $a_0=0$.
Reversing the sum and clearing denominators gives

$$
Q_d(t)=\sum_{j=0}^{d-1}(1+t)^j t^{a_j}
=t^{b-1}(1+t)^d\bigl(P(1/(1+t))+1\bigr).
$$

Write $Q_i$ for the first $i$ summands. For $1\le i\le d$,

* $t^{a_i}$ divides $Q_i$, since it divides $Q_d$ and every omitted term.
* $\deg Q_i=a_{i-1}+i-1$, since the summand degrees strictly increase.
* $Q_i(1)=1$, by the first term.

## Counting cuts by residue

Let $L$ be the smallest power of two strictly greater than $d$, so
$L\le 2d$. Every integer cut $0\le k<a_d$ belongs to one interval
$a_{i-1}\le k<a_i$. Assign it a polynomial and a weight

$$
R_k=t^{-k}Q_i,\qquad
w_k=k-a_{i-1}+1=i-\deg R_k .
$$

The divisibility above ensures $R_k$ is a nonzero polynomial.

**Claim.** For cuts $k<\ell$ in the same residue class modulo $L$,
with respective interval indices $i\le j$, one has $w_\ell\le j-i$.

Indeed, $t^{\ell-k}\equiv 1\bmod (1+t)^L$ because $1+t^L=(1+t)^L$
in characteristic two. Also $Q_j-Q_i$ is divisible by $(1+t)^i$.
Since $t$ is coprime to $1+t$, it follows that
$R_\ell\equiv R_k\bmod (1+t)^i$. These two polynomials are distinct.
Equality would give

$$
Q_j-Q_i=(t^{\ell-k}-1)Q_i .
$$

The right side is nonzero and divisible by $(1+t)^L$. The left side
is zero if $i=j$, and otherwise has multiplicity exactly $i<L$ at 1
by its first summand. Thus the nonzero difference $R_\ell-R_k$ has
degree at least $i$. As $\deg R_k<i$, we get $\deg R_\ell\ge i$,
proving the claim.

In each residue class the first weight is at most its interval index.
The claim bounds each later weight by the increase in index. Thus the
total weight in one class is at most $d$. Each interval of length
$g_i=a_i-a_{i-1}$ contributes weights $1,\ldots,g_i$. Therefore

$$
\sum_{i=1}^d \frac{g_i(g_i+1)}2\le Ld\le 2d^2,
\qquad
(b-1)^2=\left(\sum_i g_i\right)^2\le d\sum_i g_i^2\le4d^3 .
$$

This proves the odd-step bound. Restoring all $d_0$ even steps, doubling
for pairs of ticks, and allowing $n-1$ initial ticks proves the stated
deadline.

## A family requiring more than four ticks per initial bit

For every power of two $s$, replacing $P(z)$ by $P(z^s)$ multiplies
both degree and packed stopping time by $s$. Each even step becomes
$s$ divisions by $z$. For an odd step, $P(z^s)+1$ is divisible by $z^s$,
so the first $s$ inputs are odd. After $s$ steps the result is
$1+(1+z^s)(P(z^s)+1)/z^s=G(P)(z^s)$. No intermediate step can hit 1
early, by degree.

The packed integer below has degree 96 and takes 407 packed steps.
This finite check uses the integer form of $G$.

~~~python
a = 0x18deef630019ceef6adef7001
assert a.bit_length() == 97
for _ in range(407):
    assert a > 1
    a = (a >> 1) ^ (a if a & 1 else 0)
assert a == 1
~~~

Put its bit $i$ on wire $2si$ and leave all other wires zero. This
input has width $192s+1$ and first hits 1 after exactly $814s$ ticks.
An intermediate tick of a pair cannot hit 1, since that tick always
produces an even number. In particular $4n+O(1)$ is too small.
