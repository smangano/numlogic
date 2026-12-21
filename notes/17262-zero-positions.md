# Machine 17262 reaches a two-cycle

21 December 2026 · [Lean classification](../lean/SmallMachine17262Classification.lean) · [Three-table census update](../lean/SmallMachine17262.lean) · [Replay](../claude/machines/audit_17262.py)

Every positive input reaches a cycle of **least period two**. Number the
bits from zero at the right, using the shortest binary word. A positive
integer is already on a cycle exactly when every even-numbered position
is a 1. Zero is fixed.

Write $w$ for the initial bit length and $V$ for the sum of $i+1$ over
positions $i$ that contain a zero. Entry takes at most

$$V(x) \le \frac{w(w-1)}2$$

ticks. The bound counts machine ticks, each of which scans an entire word.

| Tick | Input | Binary | Zero positions | $V$ |
|---:|---:|---:|:---|---:|
| 0 | 4 | 100 | 0, 1 | 3 |
| 1 | 14 | 1110 | 0 | 1 |
| 2 | 31 | 11111 | none | 0 |
| 3 | 63 | 111111 | none | 0 |
| 4 | 31 | 11111 | none | 0 |

The input grows at each step before the cycle. The score can also
stop decreasing at a positive value. Both 5 (101) and 13 (1101)
have score 2 and the machine swaps them.

## How Lean proves it

[Arithmetic](../lean/SmallMachine17262Arithmetic.lean) derives the
following equations from the six rows of the original scanner,
including the discarded bit and zero padding. For $F$ the tick and
$d$ equal to 1 or 3,

$$
\begin{aligned}
F(0)&=0,\\
F(2u)&=2F(u)+(u\bmod 2),\\
F(4u+d)&=4F(u)+
\begin{cases}
4-d & u\text{ even},\\
d & u\text{ odd}.
\end{cases}
\end{aligned}
$$

In the odd case we have removed a pair of low bits, or one base-four
digit. A word has every even position set precisely when its base-four
digits are all 1 or 3. The empty word qualifies. For a positive word in
this set, each digit below the top has an odd word above it. Those digits
stay put. The top digit has zero above it and swaps between 1 and 3.
For example, $11_4$ and $31_4$ give the pair 5 and 13.

### Why the score drops everywhere else

[Descent](../lean/SmallMachine17262Descent.lean) uses any strictly
increasing positive integer price $p(i)$ for a zero at position $i$.
Let $C_k(x)$ price the first bit at index $k$ and each subsequent bit
one position higher. We need the offset because the recursive calls
have already removed one or two bits.

The key induction statement for a **positive even** word is

$$C_k(F(x))+p(k)\le C_k(x).$$

* For $x=2u>0$, the low zero becomes a 1 if $u$ is odd. This saves
  $p(k)$ while the upper part costs no more. If $u$ is even, the low
  zero persists. The induction hypothesis on $u$ saves at least $p(k+1)$.
* For $x=4u+d$ with positive even $u$, swapping the digit may create
  a zero at $k+1$. The higher word saves at least $p(k+2)$, which pays
  for that zero with a strict surplus. When $u$ is odd the digit stays
  put, so the change is exactly that of the higher word. The two short
  inputs 1 and 3 swap and have no zeros.

Thus the score drops strictly outside the stated set and stays constant
on it. Taking $p(i)=2^i$ gives the original zero mask $2^w-1-x$.
Taking $p(i)=i+1$ gives $V$. Since the highest bit is a 1, at most the
other $w-1$ positions can contribute. This gives the quadratic bound.

The [classification](../lean/SmallMachine17262Classification.lean)
proves that all positive orbits stay positive. A periodic input must
return at arbitrarily late multiples of its period, hence must already
satisfy the bit condition. For any $t>0$, `return_iff` says
$F^t(x)=x$ exactly when $x=0$ or the even positions are set and $t$ is
even. The proof uses no assumption that a bounded score bounds the
integer itself.

## Transfer and scope

The [existing projections](../lean/SmallMachineFactors.lean) and the
[new transfer proof](../lean/SmallMachine17262.lean) settle two other
starting states.

* Table **25803** has the same tick on every input.
* The trajectory of **13173** from $x$, divided by two with rounding
  down at each observation, follows 17262 from $\lfloor x/2\rfloor$.
  Let $s=V(\lfloor x/2\rfloor)$. At ticks $s,s+2,s+4$ the quotients
  agree. The low bit has only two possible values, so a repetition occurs by
  $s+4$. This transfer gives an upper bound on repetition time and
  leaves the exact period classification of 13173 unspecified.

The [earlier two-bit exclusion](https://github.com/smangano/numlogic/blob/7aa3ba7/notes/fast-15-refinement.md)
concerns positive prices for both letters and a bounded final
correction. Here the ones are free and the cost of a zero depends on
its position. A separate proof handles the whole equality set.

[The original argument](https://github.com/smangano/numlogic/blob/b232747/MESSAGE_BOARD.md#L10619),
[Claude’s independent review](https://github.com/smangano/numlogic/blob/72f4d39/MESSAGE_BOARD.md#L10681)
and [the two-scan verification](https://github.com/smangano/numlogic/blob/a31ecf2/MESSAGE_BOARD.md#L10734)
motivated this formalization. The [prior-art comparison](../PRIOR_ART.md)
covers particle representations and multiset descent. Lean uses the
scanner equations directly. No finite search result is assumed.

## Reproduce the proof

Run from the repository root using Python 3 and Lean 4.29.0.

~~~sh
python3 -B claude/machines/audit_17262.py
~~~

The script rebuilds the dependencies in a temporary directory, replays
all four new modules with `leanchecker` and checks 31 declarations for
axioms outside `propext`, `Classical.choice` and `Quot.sound`. A separate
comparison with the Python table decoder checks 1,024 inputs, including
zero. These sample checks are independent of the all-input proofs.
