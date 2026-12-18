# Many odd inputs are necessary across two encounters

This paper argument strengthens the [two-window estimate](switch-trap.md).
It works at both even and odd widths and for **any two consecutive
successful moves between encounters**, even if the final encounter
fails the test. It does not rule out a cycle.

## A bound for overlapping windows

Fix a width $k$, put $Q=2^k$, and number the ticks starting at index zero.
At a tick with input $x$, apply shortcut Collatz, optionally add $Q/2$
at the first tick of a pair, and reduce modulo $Q$. Write $a,b$ for
integers with $0\le a<b$ and require that the path includes ticks
$a$ through $b+k-1$. Suppose every window of $k$ ticks beginning at
$i$ for $a<i\le b$ contains at least two odd inputs. Write $n=b-a$
and let $s$ count the odd inputs at ticks $a$ through $b+k-1$.

**Theorem.** Uniformly over these paths, as $n$ tends to infinity,

$$
s\ \ge\ (1-o(1))\log_3 n\cdot\log_2\log_3 n.
$$

In particular $s/\log n$ grows without bound. The proof uses an
elementary form of Weyl differencing, given below. We first explain
how long runs of even inputs would restrict the base-four digits of a
fraction with denominator a power of three.

## Comparing columns separated by k ticks

Mark each column $j$ with $a\le j<b$ if either tick $j$ or tick
$j+k$ has odd input. At most $2s$ columns are marked, at most $s$
when $n\le k$. If the longest unmarked run has length $g$, then
$n\le 2s+(2s+1)g$. We may assume $g\ge5$, since smaller $g$ already
gives a linear lower bound.

Let $x$ be the residue immediately after the earlier run, at tick $i$.
Let $u$ be the residue before its first step. Each step of this run
sends $z$ to $(z+cQ)/2$ with $c=0$ or $1$, so

$$
2^g x/Q=J+u/Q,
$$

where the $g$ binary digits of $J$ have zeros at every other position.
The phase of these forced zeros may be either one.

Now use the $k$ ticks starting at $i$. They include $t$ odd inputs,
$2\le t\le s$, and end in the second run of $g$ even inputs. Here $g<k$ because a run of length
at least $k$ would cover this entire window. Clearing
the divisions in these ticks gives

$$
3^t x+B=hQ,\qquad B=\sum_{j=0}^{t-1}3^{t-1-j}2^{i_j}
$$

for an integer $h$, where $i_0<\cdots<i_{t-1}$ are the odd positions
relative to $i$. The controls and reductions only add multiples of $Q$.
The last summand shows $3\nmid h$. Since all odd inputs precede the
last $g$ ticks, $0<B<3^{t-1}2^{k-g}$. Consequently

$$
2^g h/3^t=J+v',\qquad 0<v'<4/3.
$$

The last two binary digits of $J$ cannot both be 1. Thus
$\lfloor(J+v')/4\rfloor=\lfloor J/4\rfloor$. In particular
$0<h/3^t<1$ and the first $g-2$ binary digits of $h/3^t$ agree
with those of $J$ padded to length $g$. If necessary drop the first
digit to put a forced zero at the beginning. Thus for some
$h'\in\{h,2h\}$ the fractional part of $h'/3^t$ has at least
$L=\lfloor(g-3)/2\rfloor$ base-four digits from $\{0,1\}$ at the
start. Still $3\nmid h'$.

The first two such digits put a fraction below $3/8$. In particular,

$$
\{4^j h'/3^t\}<3/8\quad (0\le j\le L-2),
$$

where braces denote fractional part. We will bound the length of this
run by using a progression of indices on which the phase becomes
polynomial modulo one.

## Explicit progression and differencing

Choose an integer $d\ge2$ and put

$$
M=2^{d-1},\qquad W=(d-1)(M+\lceil\log_3(4d)\rceil),
\qquad v=\left\lfloor\frac{t-W}{d}\right\rfloor,\qquad w=t-dv.
$$

Suppose $v\ge w$ and note that $w\ge W>0$. Define

$$
H=3^{v-1},\qquad q=3^w,\qquad K=2^{d+4}3^M,\qquad N=Kq.
$$

We claim $L<NH+3$. Otherwise define the unit complex sequence

$$
f(n)=\exp(2\pi i h' 4^{Hn}/3^t).
$$

Write $A(g)=N^{-1}\sum_{n=0}^{N-1}g(n)$. The first $N$ terms of $f$
lie in an arc of angle $3\pi/4$, so by projecting onto its middle
direction, $|A(f)|\ge\cos(3\pi/8)>1/3$.

By repeated cubing from $4=1+3$, we have $4^H=1+c3^v$ with
$3\nmid c$. In the binomial expansion of $(1+c3^v)^n$, terms of
degree greater than $d$ are multiples of $3^t$ because $(d+1)v\ge t$.
Thus the phase in turns is a polynomial modulo one with top term
$(h'c^d/q)\binom{n}{d}$.

For any sequence $g$ of modulus one and independent uniform shifts
$a,b$ in $\{0,\ldots,q-1\}$, set
$D_{a,b}g(n)=g(n+a)\overline{g(n+b)}$. Then

$$
|A(g)|^2 \le \mathbb E_{a,b}|A(D_{a,b}g)|+4/K.
$$

Indeed, shifting the average by $a$ changes it by at most $2q/N$,
so averaging over the shifts changes the squared modulus by at most
$4q/N$. Apply Cauchy–Schwarz over $n$ to the shifted average and
expand the square to obtain the displayed inequality.

Iterate $d-1$ times with fresh independent shifts. More explicitly,
if $b_j$ is the expected absolute average after $j$ differences, then
$b_j^2\le b_{j+1}+4/K$ by Cauchy–Schwarz. Since $0\le b_j\le1$,
squaring at most doubles the accumulated error, giving

$$
|A(f)|^M\le b_{d-1}+4(M-1)/K.
$$

The final phase is linear with slope

$$
\frac{h'c^d}{q}\prod_{j=1}^{d-1}(a_j-b_j'),
$$

where $b_j'$ denotes the second shift at stage $j$. The factor $d!$
from differencing cancels the denominator in the leading coefficient
of the binomial polynomial. As $N$ is a multiple of $q$, the linear
average vanishes unless $q$ divides the product. This requires some
difference to be divisible by $3^{\lceil w/(d-1)\rceil}$. The shifts
are uniform modulo that power, so the union bound gives

$$
b_{d-1}\le(d-1)3^{-\lceil w/(d-1)\rceil}<3^{-M}/4.
$$

Also $4(M-1)/K<3^{-M}/4$. This contradicts $|A(f)|>1/3$,
proving the claim.

## The asymptotic estimate

For sufficiently large $t$ take
$d=\lfloor\log_2 t-4\log_2\log_2 t\rfloor$. Then
$W\le w<W+d$, so $w=O(t/(\log t)^3)$, while
$v\sim t/\log_2 t$. In particular $v\ge w$. Since
$\log_3 K=O(d+M)$, the explicit bound yields

$$
\log_3 L\le(1+o(1))t/\log_2 t.
$$

For bounded $t$ the number of such digits is bounded too. Indeed 4 has
order $3^{t-1}$ modulo $3^t$ by repeated cubing. Over a full period
$4^j h'$ therefore takes every residue congruent to $h'$ modulo three.
One of $3^t-1,3^t-2$ occurs, giving a fraction above $1/2$ since $t\ge2$.

Since $g\le2L+4$, the same asymptotic upper bound holds for $\log_3 g$.
Use $t\le s$ and the fact that $z/\log z$ is eventually increasing.
Then $n\le2s+(2s+1)g$ gives $\log_3 n\le(1+o(1))s/\log_2 s$.
This first implies $s\ge\log_3 n$ for large $n$, and substituting
that lower bound in $\log_2 s$ proves the theorem.

## Application to any two moves A or B

Start at an [encounter](switch-encounters.md), and make two moves
between encounters. Both initial tests must pass, and either move
may be A or B. Each move takes between $k-2$ and $k+1$ ticks, so the
path includes at least $2k-4$ ticks. Write $j$ for the length of the
first move. The encounter at tick $j$ forces the two consecutive odd
inputs at $j+1$ and $j+2$. In fact its ordinary successor is forced
and hence odd, and its middle must be odd to feed this guard. The
first $k$ parities are independent of controls.

Take $a=3$, $b=k-4$ for $k\ge8$. Each window of $k$ ticks starting
at $4\le i\le k-4$ includes both of these odd inputs, because
$i\le k-4<j+1$ and $i+k-1\ge k+3\ge j+2$. The theorem applies with
$n=k-7$, giving at least

$$
(1-o(1))\log_3 k\cdot\log_2\log_3 k
$$

odd inputs on the two moves. At even widths each move consumes exactly
one odd first input, and at odd widths exactly one odd middle input,
as follows from the initial window and the move lengths. At odd width
the last middle tick of move A lies one step beyond the initial
parity data and is even because the first control appends zero. Hence all
but two of the required odds lie in the other phase. No periodicity
hypothesis is needed. A cycle using B alone would have to meet this
bound across each two consecutive moves.

The same estimate applies to the [earlier count-two traps](switch-trap.md)
at width $2r$, by using the theorem on $2k$ ticks with $a=0,b=k$.
For a path staying at count two every window of $r$ pairs contains
two odd first inputs, so every window of $k$ ticks still includes two
such inputs even when it starts at a middle tick.

## A stronger average bound on cycles

On a periodic sequence of moves A and B, the same leading bound holds
for the **average per $k$ ticks**. Let $P$ be a period in ticks
consisting of complete moves, $S$ its number of odd inputs, and $t_i$
the odd count in the $k$ ticks beginning at index $i$. Reading indices
cyclically gives $\sum_{i=0}^{P-1} t_i=kS$.

Each encounter supplies two consecutive odd positions. The distances
between the first positions of successive such pairs range from $k-2$
to $k+1$. A window with $t_i<2$ can start only one or two ticks after
one of these first positions. All other windows contain a full pair.
Thus the fraction with $t_i<2$ is at most $2/(k-2)$.

Mark each index $j$ if $j$ or $j+k$ has an odd input. At most $2S$
indices per period are marked. Write $g_i$ for the length of the
unmarked run immediately preceding $i$. The gap proof above needs only
the window beginning at $i$. Hence if $2\le t_i\le R$, then
$g_i\le G(R)$ for some bound with

$$
\log_3 G(R)\le (1+o(1))R/\log_2 R.
$$

A position with such a short run must occur within $G(R)+1$ ticks
after a mark. There are therefore at most $2S(G(R)+1)$ of these
positions in a period.

Fix $0<\varepsilon<1$ and let
$R=\lfloor(1-\varepsilon)\log_3 k\cdot\log_2\log_3 k\rfloor$.
Then $G(R)\le k^{1-\varepsilon+o(1)}$. If $kS/P<R$, the fraction
having $2\le t_i\le R$ is at most $2R(G(R)+1)/k=o(1)$. The fraction
with $t_i<2$ is also negligible. Thus in either case
$kS/P\ge(1-o(1))R$. Since $\varepsilon$ was arbitrary, we have

$$
\frac{kS}{P}\ge(1-o(1))\log_3 k\cdot\log_2\log_3 k.
$$

For example, a fixed point of move B repeats after $k-1$ ticks at
odd width, so its single move must already contain this asymptotic
number of odd inputs.
