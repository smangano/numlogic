# Exactly which infinite sequences of the two paths occur?

**Paper proof.** Follow the parities of successive inputs to the
[carry switch](five-state-switch.md) at $k=5$, beginning at tick zero.
Consider infinite concatenations of the two paths from the
[cycle construction](switch-family.md),

$$I=10,\qquad B=10\,10\,11\,10\,10\,00.$$

Measure path lengths in **pairs** of ticks, so $I$ has length 1 and
$B$ has length 6. Write $P^\infty$ for infinite repetition of a finite,
nonempty list $P$ of these paths.

**Theorem.** A positive integer realizes an infinite concatenation
if and only if the concatenation has one of the following forms.

1. $P^\infty$, where the length of $P$ in pairs is a power of two.
   The integer is on a cycle from the start.
2. $I P^\infty$, where $P$ again has power-of-two length and ends
   with $B$. The integer joins the cycle after exactly **one tick**.

The integer is unique. There is no assumption on its high bits. This
classifies only the stated language of parity sequences for $H_5$.
For example, $657409\to1119234\to559617$ realizes the second case
with $P=I^2B$. The 16-cycle through $559617$ contains $1119234$.

## Recovering the entire input from its parities

Temporarily allow infinite binary strings, indexed from the low bit.
Each output bit depends on finitely many input bits. Two strings with
first difference at position $j>0$ take the same branch and first
differ after one tick at position $j-1$. For halving this is immediate.
In the odd scan they reach bit $j$ in the same carry, and the two input
bits give distinct emissions. Hence their parities differ at tick $j$.
This proves uniqueness even among infinite strings.

For any infinite concatenation, use the low residues in the
[two-path table](switch-family.md#two-paths-on-five-low-bits), starting
at residue 1. At pair $i$ denote its two parities by $p_i,q_i$ and
the prescribed bit on wire 5 by $a_i$. Only pairs 1 and 4 of each
$B$ have $a_i=1$, numbering within $B$ from 1. In the high part,
beginning at wire 5, put the coefficients of a formal power
series $A_i(z)$ on positions $0,2,4,\ldots$, with zeros between them.
At the intermediate tick the allowed positions are $1,3,5,\ldots$.

The [two-tick equations](switch-family.md#closing-the-high-bits-exactly)
are local and hold for formal series over $\mathbb F_2$ too. They are

$$zA_{i+1}=R_i A_i+E_i,\qquad
R_i=(1+z)^{p_i+q_i},\qquad E_i=a_i(1+q_i z).$$

These equations have a solution for every concatenation. Since each
$R_i$ has constant term 1, put

$$A_i(z)=\sum_{j\ge0}\frac{z^j E_{i+j}}{\prod_{u=0}^j R_{i+u}}.$$

Each coefficient is a finite sum. Separating the first term gives the
equations, and $A_i(0)=a_i$ ensures that the intermediate series
$((1+p_i z)A_i+a_i)/z$ is defined. Thus the construction gives an
actual infinite-bit trajectory with the prescribed parities. By
uniqueness, any positive integer realizing them must have precisely
these bits. It exists exactly when $A_0$ is a polynomial.

## A spacing condition rules out all other periods

Let $f_j$ be 1 when a $B$ begins at pair index $j$ and 0 otherwise,
with indexing from 0. Define $F(w)=\sum_{j\ge0}f_j w^j$.
Set $w=z/(1+z)$, so $z=w/(1+w)$. At the start of a $B$ at index $j$,
the previous paths have contributed exactly $j$ odd ticks. Its two
nonzero terms in the formula for $A_0$ have cumulative odd counts
$j+1$ and $j+5$. They contribute

$$w^j\left(\frac{1}{1+z}+\frac{z^3}{(1+z)^5}\right).$$

Summing over the starts gives

$$A_0\left(\frac{w}{1+w}\right)=(1+w)(1+w^3+w^4)F(w).$$

If $A_0$ is a polynomial, choose a power of two $M\ge8$ larger than
its degree. Since $(1+w)^M=1+w^M$, we have

$$
G(w)=(1+w^M)F(w)=
\frac{(1+w)^{M-1}A_0(w/(1+w))}{1+w^3+w^4}.
$$

The numerator is a polynomial of degree at most $M-1$. At most one
$B$ starts in any six consecutive pairs. The coefficients of $G$
are the XOR of the starts and a shifted copy, so their upper density
of ones is at most $1/3$.

Beyond the numerator, the coefficients satisfy
$g_n=g_{n-3}+g_{n-4}$ in $\mathbb F_2$. A nonzero tail repeats
the word $000100110101111$ up to rotation. Indeed its cyclic
four-bit windows exhaust all 15 nonzero states of this recurrence.
That would have density $8/15$. Thus $G$ is a polynomial, and
multiplying by the denominator shows $\deg G\le M-5$ when $G\ne0$.

Conversely, if $G$ is a polynomial with that degree bound, then
$(1+w^3+w^4)G(w)$ has degree at most $M-1$. Substituting
$w=z/(1+z)$ and multiplying by $(1+z)^{M-1}$ gives a polynomial
$A_0(z)$.

Consequently the starts repeat every $M$ pairs from the beginning,
and the latest possible start in the first period is $M-5$. If it
is at most $M-6$, each path fits inside its period, giving the first
case. This also covers no starts at all. A start at $M-5$ instead
puts the last pair of that $B$ at index $M$. Thus $f_0=f_M=0$,
the initial path is $I$, and pairs 1 through $M$ form a complete
repeating list ending in $B$. This gives the second case. Both cases
satisfy the degree condition, taking a repeated period if needed.

A purely periodic parity sequence forces a periodic orbit by uniqueness.
In the second case the first pair $10$ agrees with the last pair $00$
of $B$ on its second tick. The entire sequence from tick 1 is therefore
periodic with period $2M$. The first bit differs from the bits at
all positive multiples of $2M$, excluding any period from tick zero.

## Exact number of cycles in this language

This is a [fixed-density Lyndon word count](https://www.socs.uoguelph.ca/~sawada/papers/fixDenRank.pdf#page=2)
once the [realization by the carry switch](switch-prior-art.md) and
the correspondence of rotations below are established.

For $s\ge8$ a power of two, the number of distinct cycles of least
period $2s$ represented by these paths, up to cyclic rotation, is

$$
\sum_{j=1}^{\lfloor s/6\rfloor}
\frac{\binom{d}{j}-e(d,j)}{d},
\qquad d=s-5j,\qquad
e(d,j)=
\begin{cases}
\binom{d/2}{j/2} & j\text{ even},\\
0 & j\text{ odd}.
\end{cases}
$$

There are $j$ copies of $B$ and $s-6j$ of $I$, hence $d$ paths.
On the cyclic parity string every occurrence of $111$ starts four
ticks after the start of a $B$, exactly once per $B$. This locates
every $B$ and leaves only $I$ pairs in the gaps. Rotations matching
two such strings preserve these boundaries.

Since $2s$ is a power of two, any shorter period forces a repetition
of the first half. By the boundary observation this repeats a whole
list of paths. The number of such lists is $e(d,j)$. Each remaining
list has $d$ distinct rotations by whole paths. Uniqueness makes
the least parity period the least integer period. The [transfer
argument](switch-family.md#moving-the-cutoff-without-losing-the-cycle)
gives these same parity patterns at every stated larger cutoff,
where the count provides a lower bound for the full machine.

| Pairs $s$ | 8 | 16 | 32 | 64 |
|---|---:|---:|---:|---:|
| Cycles | 1 | 3 | 94 | 147,158 |

The count has order $\alpha^s/s$ where $\alpha>1$ satisfies
$\alpha^6=\alpha^5+1$. Indeed the number $C_s$ of lists before
identifying rotations obeys $C_s=C_{s-1}+C_{s-6}$ for $s\ge6$,
with $C_0=\cdots=C_5=1$. Induction bounds $C_s$ between
$\alpha^{s-5}$ and $\alpha^s$. Remove the $C_{s/2}$ repeated
lists, then observe that each class has between $s/6$ and $s$ lists.

The following checks reproduce the recurrence and count in Python 3.

~~~python
from math import comb

g = [0, 0, 0, 1]
for _ in range(15):
    g.append(g[-3] ^ g[-4])
assert g[:4] == g[-4:] and sum(g[:15]) == 8
assert len({tuple(g[i:i+4]) for i in range(15)}) == 15

def count(s):
    total = 0
    for j in range(1, s//6 + 1):
        d = s - 5*j
        e = 0 if j % 2 else comb(d//2, j//2)
        q, rem = divmod(comb(d, j) - e, d)
        assert rem == 0
        total += q
    return total

assert [count(s) for s in (8, 16, 32, 64)] == [1, 3, 94, 147158]
~~~
