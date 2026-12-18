# What both return choices would have to pay for

A [passing encounter](switch-return-words.md) can loop even when the
ordinary Collatz part contracts sharply. The [width-67 example](switch-compensation.md)
does exactly this. The missing quantifier is **every sequence of A and B**.

We obtain two different kinds of progress on the controlled low graph
of the carry switch.

* **Exclusions by computation.** A [one-state trap](switch-common.md)
  requires width at least 91 and at least 37 odd ticks in its shorter
  move. Through width 57 even the starts that can keep passing along a
  single infinite path admit just one such path each. Ten cycles use
  one move throughout and one alternates the two moves.
* **Necessary conditions in Lean.** A trap of any size must contain a
  state with two return paths beginning with opposite moves. In fact it
  must support arbitrarily long binary messages encoded by returns with
  **identical elapsed time, odd count, starting and ending state**.
  The additive terms distinguish every message. The first differing
  choice determines an exact power of two, the last differing choice
  an exact power of three up to a fixed factor. One family of rational
  fixed points has bounded cancellation in its denominators.

The results leave open the existence of larger traps and of singleton
traps beyond these bounds. The graph here belongs to the modified
machine. None of the exclusions is a convergence test for ordinary
positive-integer Collatz.

## A cycle with two moves can have only one way through

At width 45 the following encounters form a cycle.

| State | Passing move | Next state | Other move |
|---:|:---:|---:|:---:|
| 12,781,521,551,815 | B | 13,513,943,627,463 | A fails |
| 13,513,943,627,463 | A | 12,781,521,551,815 | B fails |

This cycle uses both moves. Neither state can return along two paths
with different first moves. We need the latter property.

Fix a width $k\ge5$ and write $Q=2^k$. A trap is a nonempty closed
set of passing encounters. From any state surviving every finite word,
there is a reachable state $x$ to which **every** forward path can
return. For a proof, take a finite list containing every reachable
state. If the first entry is unreachable, delete it. If it is reachable
but some continuation from it can never get back, follow that
continuation and delete it. In either case the list gets shorter. The
remaining alternative gives $x$. The property persists at every state
reachable from $x$.

In particular there are passing loops $U$ and $V$ based at $x$ whose
first moves are respectively A and B. Excluding all such forks suffices
for a common escape word at that width. Existence of a fork alone would
leave open whether other choices can escape.
[Lean checks this reduction](../lean/SmallMachineTwoLoops.lean).

## Equal costs with different first moves

Use the [previous affine accounting](switch-compensation.md). For a
walk $w$ from $x$ to $y$, let $P_w$ be elapsed shortcut ticks, $S_w$
the number of odd inputs, $C_w$ the ordinary contribution of the
odd increments, and $M_w$ the signed contribution of controls and
reductions in units of $Q$. Then

$$
2^{P_w} y=3^{S_w}x+C_w+Q M_w.
$$

An odd tick contributes 1 to the local ordinary numerator. A control
$a$ and a wrap count $c$ contribute $a-2c$ to the local signed
numerator. If the second walk starts at the end of the first, then

$$
C_{uv}=3^{S_v}C_u+2^{P_u}C_v,\qquad
M_{uv}=3^{S_v}M_u+2^{P_u}M_v.
$$

Now encode a zero by $UV$ and a one by $VU$. They have the same
costs $P=P_U+P_V$, $S=S_U+S_V$ and opposite first controls. For
every $n\ge1$, all $2^n$ messages return to $x$ in $nP$ ticks with
$nS$ odd inputs. They even use the same numbers of A and B moves.

**The odd fraction can be kept small.** The [half bound](switch-odd-upper.md)
provides a loop with $2S_U\le P_U$ inside the recurrent region.
Use its base and name that loop first, swapping the roles of A and B
if necessary. Take an opposite return and append as many copies of
the first loop as needed. For every integer $m>0$ this gives a code
at the same base with

$$
m(2S)\le(m+1)P.
$$

Thus one can require the odd fraction to be at most $1/2+1/(2m)$
for the **entire family**. The time per letter can grow with $m$.
[Lean checks the construction](../lean/SmallMachineLoopBudget.lean).

## What the two ends of a message determine

For a message $w$, write $C(w)$ and $M(w)$ for the contributions of
its encoded walk. Set $a=2^P$, $b=3^S$, $D_n=a^n-b^n$ and
$\Delta=C(1)-C(0)$. The one-letter signed coefficients have opposite
parities. The first controls differ, all wraps subtract even numbers,
all subsequent terms carry a factor of two, and the multiplier on the
first control is odd. Since both letters close,

$$
\Delta=-Q(M(1)-M(0)),\qquad v_2(\Delta)=k.
$$

Here $v_p(d)$ counts how many factors of a prime $p$ divide a nonzero
integer $d$, ignoring sign. If two different $n$-letter messages $w,z$
agree on their first $j$ letters and their last $t$ letters, taking
both matches as long as possible, then

$$
\begin{aligned}
v_2(C(w)-C(z)) &= k+jP,\\
v_3(C(w)-C(z)) &= v_3(\Delta)+tS.
\end{aligned}
$$

To see both at once, number letters from zero and expand the composition.

$$
C(w)-C(z)=\Delta\sum_{i=0}^{n-1}(w_i-z_i)a^i b^{n-1-i}.
$$

After division by $a^j$ the first nonzero summand in the sum is odd
and all later ones are even. After division by $b^t$ the last nonzero
summand is a unit modulo three and all earlier ones are multiples of
three. For example, $0100$ and $0010$ have a common first zero and a
common last zero. The difference is $\Delta ab(b-a)$, with exactly
the predicted powers. Each extra common letter shifts a whole block
of digits at the corresponding end.

The [Lean code](../lean/SmallMachineLoopCode.lean) proves injectivity, the
two exact divisions, and the interval estimate below. In particular
$M(w)-M(z)=-(C(w)-C(z))/Q$ is also nonzero. So even at fixed costs
and fixed endpoints the algebra would require exponentially many
distinct, exactly compensating signed contributions.

**Unequal loops.** There is also a version without matching costs.
Write $D_w=2^{P_w}-3^{S_w}$. For any two loops from the same state
whose first differing move follows a common prefix $u$,

$$
v_2(C_wD_z-C_zD_w)=k+P_u.
$$

The [Lean proof](../lean/SmallMachineSplit.lean) first separates
$3^{S_z}M_w-3^{S_w}M_z$ at exactly $P_u$ powers of two. Appending
the two denominator terms involving $2^{P_z}$ and $2^{P_w}$ cannot
alter that valuation. This part needs neither passing tests nor a
contraction estimate.

## A consequence for ordinary rational Collatz cycles

Keep $k\ge32$ for the Lean interval bound. For a nonempty message,

$$
0\le C(w)<3D_n,\qquad
c(w)=\frac{C(w)}{D_n}=x-Q\frac{M(w)}{D_n}.
$$

Thus all $2^n$ points lie in the same real interval $[0,3)$ and
have the same low $k$ binary digits $x$ when odd denominators are
inverted modulo $Q$. Their next digits distinguish the choices.
$D_n$ is prime to both 2 and 3. The [finite interval checks](switch-compensation.md#the-remaining-widths)
cover the smaller widths separately.

The following interpretation is a paper argument. Freeze the ordinary
input parities of the encoded walk and form the affine maps
$z\mapsto(3^p z+p)/2$ for $p\in\{0,1\}$. Their composition fixes
$c(w)$. Each cyclic rotation gives the corresponding point of this
orbit with the same odd denominator before reduction. The numerator
modulo two is exactly its first parity, since the first term is
multiplied by an odd number and all later terms are even. These are
therefore genuine cycles of the ordinary shortcut rule on rationals
with odd denominator. The points are positive since an odd input
occurs. At the base they cannot be integers, since $x\bmod8$ is
6 or 7. Distinct points need not give distinct cycles. There are at
least $2^n/(nP)$ cycles up to rotation for a fixed message length.

**Almost the entire denominator survives.** For $w=0^n1$ we have

$$
D_1 C(w)-C(0)D_{n+1}=a^n D_1\Delta.
$$

Any common divisor of $C(w)$ and $D_{n+1}$ is odd. It therefore divides
the fixed nonzero integer $D_1\Delta$. Lean proves this divisibility
in `Pair.cancellation`. The reduced denominator is consequently at least

$$
\frac{2^{(n+1)P}-3^{(n+1)S}}{|D_1\Delta|}.
$$

In particular, these cycles have **least period exactly $(n+1)P$ for
all sufficiently large $n$**. Otherwise a proper period $d$ would be
at most $(n+1)P/2$. Its own positive cycle equation bounds the reduced
denominator by $2^d$, contradicting the lower bound as $n$ grows.
This last growth argument is on paper. It is conditional on two
passing returns existing at the same state.

## What the finite graph shows

Enumerate every six-move word passing the entry and all six later tests
at widths 5 through 57. For each source retain the first move of each
such word. There are 3,014 rows from 2,828 distinct width-state pairs.
Every source has **exactly one** surviving first move. Hence an infinite
passing walk must follow a partial function. Conversely every cycle
of that function and every path leading into one passes forever.

| Width | Repeating moves | States on cycle | Starts reaching it |
|---:|:---:|---:|---:|
| 6 | A | 1 | 1 |
| 8 | A | 1 | 1 |
| 18 | B | 1 | 1 |
| 24 | B | 1 | 1 |
| 29 | A | 1 | 4 |
| 32 | B | 1 | 3 |
| 37 | A | 1 | 4 |
| 38 | A | 1 | 5 |
| 44 | B | 1 | 9 |
| 45 | BA | 2 | 5 |
| 47 | A | 1 | 2 |

Only 36 starts admit an infinite passing sequence. Each enters its
cycle within at most two moves. This classifies the infinite surviving
paths in the tested range, a stronger description than the existence
of an escape word. No uniform six-move claim follows.

## Reproduction and limits

~~~sh
python3 -B claude/machines/audit_two_loops.py
clang++ -O3 -std=c++17 claude/machines/switch_encounters.cpp -o /tmp/encounters
/tmp/encounters 5 57 --passing 6 > /tmp/pass6
python3 -B claude/machines/audit_two_loops.py --passing /tmp/pass6
~~~

The [audit](../claude/machines/audit_two_loops.py) rebuilds the Lean
proofs from source and checks the axiom reports. It also covers the
[short-walk decoder and high-bit obstruction](switch-high-phase.md).
The second invocation replays the enumerated graph in Python. Completeness
of that list relies on the C++ enumeration. The [singleton searches](switch-common.md)
have their own commands.

These constraints expose a limit of the additive argument. Starting
with two actual returning paths, concatenation automatically makes all
their payment identities consistent. To exclude a trap we need a
restriction on **which paths can close together**. The singleton
search exploits the alignment of the two periods. That alignment
disappears as soon as a return passes through other encounters.
