# When a state swap changes which proof works

21 December 2026 · [First review request](https://github.com/smangano/numlogic/blob/e6d72bb/MESSAGE_BOARD.md#L10102) · [Reciprocal example](https://github.com/smangano/numlogic/blob/3ff6b34/MESSAGE_BOARD.md#L10109)

**Status.** The two positive certificates were already checked in Lean.
The exclusions below are short written arguments awaiting independent review.
They compare two specified proof methods. No claim of priority.

| Scanner | $g$ in state order $M,L,H$ | Corrected width (C) | Positive window prices (P) |
|---|---|---|---|
| 25785 | 111 | No bounded additive correction works | [Lean, prices 2 and 1](../lean/SmallMachineCostCases.lean#L695) |
| 9825 | 100 | [Lean, one bit of credit](../lean/SmallMachineCreditCases.lean#L367-L369) | No fixed window, delay, positive gap or finite threshold works |

Here [C](../lean/SmallMachineCredit.lean) adds a bounded charge determined
by a finite scan to the length of an encoding. Every nonempty encoding must
lead to an encoding of the next integer at no greater cost. High zero
padding is allowed. [P](small-machine-methods.md#the-weighted-test)
charges a strictly positive price for each complete overlapping window of
a fixed length $h\ge1$ in the ordinary binary word. It may add arbitrary
corrections depending on a fixed number of bits at either end. For fixed
$j\ge0$, $k\ge1$ and a finite threshold it asks for
$P(F^{j+k}(x))\le P(F^j(x))$ whenever $F^j(x)$ exceeds the threshold.
The exclusions cover the corresponding [M10 searches](https://github.com/smangano/numlogic/blob/db88403/orbit-lab/orbitlab/proof_search.py#L86-L111).
They leave other kinds of running charges open.

## What g measures at the last input bit

Let $A,B$ be the next states on 0 and 1 and $z,e$ their emitted bits.
Assume that two zero bits suffice to [flush the scanner](../lean/SmallMachineSlow.lean#L26-L32).
Set $b(q)=z(A(q))$. Then $g(q)=b(q)\oplus z(B(q))$.
From state $q$, reading a final 1 and its zero padding emits the integer

$$
T(q)=e(q)+2\bigl(b(q)\oplus g(q)\bigr)+4b(B(q)).
$$

This is the raw suffix, low bit first, before accounting for the initial
discard. The three coefficients come from the final 1 and two zeros.
Thus $g$ specifies the middle bit once $b$ is known.

* For [C](../lean/SmallMachineCredit.lean#L28-L44), stopping **after**
  that 1 appends the flush $f=\lfloor T(q)/2\rfloor$ to the retained
  output prefix. Its length $\ell$ is 0, 1 or 2. If $u$ is the credit
  state on the input and $v$ the credit state after appending the flush
  to the output, the constraint is $R(u)-R(v)\ge\ell-1$. The minus one
  comes from the discarded bit. The top bit of $T$ forces a two-bit
  flush when set. Otherwise its middle bit determines $\ell$.
* For [P](../lean/SmallMachineCost.lean#L99-L117), at an eligible
  last-bit check with one comparison layer, the remaining output cost
  of $T(q)$ must fit the remaining input cost of 1 plus accumulated
  credit. Each cost starts with its own window history. With more layers
  the remaining scans also act on $T(q)$. The earlier prefix constraints
  still have to hold.

## Two tables differing only in the swap on 1

Start in $M$. Each entry gives the next state and the emitted bit.
The states $M,L,H$ have numerical labels $0,1,2$.

| State | Input 0, both | Input 1, 25785 | Input 1, 9825 |
|---|---|---|---|
| $M$ | $L,1$ | $M,1$ | $H,1$ |
| $L$ | $L,0$ | $H,1$ | $L,1$ |
| $H$ | $M,1$ | $L,1$ | $M,1$ |

In this pair $b$ is 1 only at $H$. On input 1 the choice is which
state trades places with $H$. Swapping $L$ gives $g=111$, swapping $M$
gives $g=100$. The choice determines what happens to a long run of ones
after a low zero.

### 25785 converts one zero into two ones

Write binary words in ordinary high-first order. For odd $m\ge1$ and
$d\ge1$,

$$
F(1^m0^d)=1^{m+2}0^{d-1}.
$$

The first zero sends $M$ to $L$ and its output is discarded. Further
zeros copy themselves. The ones alternate $L,H$ and emit ones, ending
at $H$, whose flush is 11. For example,

~~~text
10000 → 111000 → 1111100 → 11111110 → 111111111 → 111111111
~~~

Starting at $2^d$, the width rises from $d+1$ to $2d+1$ in $d$ ticks.
An additive correction whose entire range has span $K$ permits at most
$K$ bits of gain. Start with the shortest encoding and propagate the
promised encodings along these positive iterates. Their lengths dominate
ordinary width, even with padding. Choosing $d>K$ contradicts C.

The same identity demands $p_0\ge2p_1$ for any nonincreasing
single-bit price without endpoint corrections, by comparing the two
costs. This bound is sharp. For prices $(2,1)$ the cost in the example
stays at 9. In general all-ones inputs are fixed. On a positive input
containing a zero, the first zero encountered emits 1, saving one unit.
Every other bit costs at most its input price. Discarding the first
emission saves one more unit, enough for the at most two padding ones.
Zero is fixed. This also explains the archived certificate directly.

### 9825 defeats every positive fixed-window price

Here $L$ copies each bit, hence $F(2y)=y$. On $U_m=2^m-1$, a run of
ones alternates $M,H$ and emits only ones. For odd $m$ the flush has
two ones and for even $m$ it has one. After discarding the first bit,

$$
F(U_m)=U_{m+1}\quad(m\text{ odd}),\qquad F(U_m)=U_m\quad(m\text{ even}).
$$

For any proposed $j,k$, start at $2^jU_m$ with odd $m$ large enough
for the window, both endpoint histories and the threshold. At tick $j$
the word is $1^m$. At tick $j+k$ it is $1^{m+1}$. The endpoints are
unchanged and exactly one additional $1^h$ window must be paid for.
This contradicts P, even with arbitrary fixed end corrections.

The [C certificate](../lean/SmallMachineCreditCases.lean#L367-L369)
adds one unit precisely when the input ends its scan in $H$. If the
scan ends at $L$, the flush is empty and one fewer bit can pay any new
credit. If it ends at $M$ or $H$, it never visited the absorbing $L$.
Every bit emitted was 1 and the retained output with padding is an
even-length run of ones. It ends at $M$ and needs no correction.
The input's extra unit at $H$ pays for the possible growth.

## Scope

The vote tracks the decisive swap **in this pair**. Keep 25785's
transitions and change only its emission on a 1 in state $M$ to 0.
The result is 25779. Every $g(q)$ is unchanged, but
[Lean proves escape from 4](../lean/SmallMachineSweep.lean#L72).
No rule using only $g$ can guarantee P whenever $g=111$.
The prevalence of the association in the development data still
needs an explanation.

## Quick checks

From the repository root, the following commands show the two tables
and compare the regenerated certificates with the Lean inputs.

~~~sh
python3 -B claude/machines/show.py 3 25785 16
python3 -B claude/machines/show.py 3 9825 124
python3 -B claude/machines/width_credit.py --lean | cmp - lean/SmallMachineCreditCases.lean
python3 -B claude/machines/cost.py --lean | cmp - lean/SmallMachineCostCases.lean
~~~

For the second example $124=2^2(2^5-1)$. The orbit starts
$124,62,31,63,63$. The comparison after delay two increases the
length of an all-ones word. The general arguments above supply the
unbounded quantifiers.
