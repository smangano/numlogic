# When two odd first ticks are too few

Work in the [low pair graph](switch-home.md) at even width $k=2r$,
with $Q=4^r$. Let $F(x)$ count odd inputs at offsets $0,2,\ldots,2r-2$
of the ordinary shortcut orbit starting at $x$. These are also the first
inputs of the next $r$ pairs along any legal path of that length.
The controls cannot change the first $k$ parities.

The [reduction to a smaller home test](switch-home.md) shows that every
start can reach a special state with $F\le2$. Can we then stay within
this bound all the way home? The distinction between an arbitrary state
with $F\le2$ and one of the special states matters.

## A cap of three is necessary and sufficient at one start [Lean]

Take $k=22$ and start at 864992. Successive controls 01110111100
take the following cycle back to its beginning.

```text
864992 → 216248 → 1102638 → 3972707 → 1598560 → 399640
       → 1148486 → 4007093 → 1956744 → 1537762 → 1153322 → 864992
```

All eleven vertices have $F=2$. At 3972707 and 4007093 the guard
forces control 1. At the other nine vertices, taking the alternative
control would exceed the cap. Thus **no legal path staying at or below
two can reach zero from this cycle**. The first-tick parity word is
00010001000. Its two ones are separated, so this example leaves open
the question for the packed starts in the reduced test.

Allow three and the controls 010101001111000000001101101 reach zero
from 864992 in 27 pairs. The first departure from the cycle takes
1102638 to 826979, where $F=3$.

[SmallMachineTrap](../lean/SmallMachineTrap.lean) checks closure and the
explicit escape. Its theorem `sharp` proves that the existence of a
path from 864992 to zero with $F$ bounded by $c$ at every pair boundary
is equivalent to $3\le c$. This cap counts odd first ticks, independently
of the credit accumulated along the path.

## An obstruction to extending traps by adding even pairs [paper]

Consider any path of $2r$ pairs in which **every** consecutive window
of $r$ pairs contains at least two odd inputs, counting both ticks.
Let $s$ be the total number of odd inputs on the path and put
$m=\lceil\log_4(3^s)\rceil$. Then

$$r\le s+(s+1)(m+2^m).$$

In particular, along a path with $F=2$ throughout, the two halves
together have exactly four odd first ticks. Hence the number of odd
middle ticks in every such segment must grow without bound as $r$
grows. This applies to cycles of any length by traversing them as often
as needed. It rules out keeping a bounded number of odd middle ticks
and stretching only the runs of even pairs.

### Proof

Lay the two halves of the path in parallel. Mark a column if either
pair in it contains an odd input. At most $s$ columns are marked.
There are at most $s+1$ gaps, counting the ends. If $L$ is the largest
number of consecutive unmarked columns then
$r\le s+(s+1)L$. It suffices to treat $L>m$.

Let $x$ be the residue immediately after that gap in the first half.
The preceding $L$ pairs each read 00, as do the final $L$ pairs in
the window of $r$ pairs starting at $x$. A pair reading 00 sends $z$
to $(z+aQ)/4$ for a control $a\in\{0,1\}$. Thus

$$4^L x/Q=J+u/Q,$$

where $0\le u<Q$ is the residue before the first gap and $J$ is an
$L$-digit base-four numeral using only 0 and 1, allowing leading zeros.

Write $t$ for the number of odd ticks in the window starting at $x$,
so $2\le t\le s$. Clearing the divisions in these $2r$ ticks gives

$$3^t x+B=hQ,\qquad B=\sum_{j=0}^{t-1}3^{t-1-j}2^{i_j},$$

where $i_0<\cdots<i_{t-1}$ are the odd-input positions numbered from
zero. Indeed, the coefficient of the final residue is $2^{2r}=Q$,
and every control and wrap contributes a multiple of $Q$.
The last summand shows that $3\nmid B$, so $3\nmid h$.
All odd ticks precede the final gap. Consequently

$$0<B\le 3^{t-1}\sum_{i=0}^{2(r-L)-1}2^i
       <3^{t-1}4^{r-L}.$$

It follows that $4^L h/3^t=J+v$ with $0<v<4/3$.
Since the last digit of $J$ is at most 1,
$\lfloor (J+v)/4\rfloor=\lfloor J/4\rfloor$.
Thus $h/3^t$ lies in $(0,1)$ and its first $L-1$ base-four digits
are all 0 or 1.

For $0\le j\le L-2$ the fractional parts of $4^j h/3^t$ are below
$1/2$. They must be distinct. Indeed, 4 has order $3^{t-1}$ modulo
$3^t$, since $4^{3^i}-1$ is divisible by exactly $3^{i+1}$ in powers
of 3, by induction using the binomial expansion of a cube. A full
period therefore runs through all residues congruent to $h$ modulo 3,
including one of $3^t-1,3^t-2$. Both give fractions above $1/2$ for
$t\ge2$. The list cannot contain a full period.

The first $L-m$ of those fractions have at least $m$ initial base-four
digits from $\{0,1\}$. They occupy at most $2^m$ intervals of length
$4^{-m}\le3^{-t}$. Each half-open interval holds at most one distinct
fraction with denominator $3^t$. Therefore $L-m\le2^m$, as claimed.
