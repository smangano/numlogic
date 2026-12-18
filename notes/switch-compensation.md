# What supplies the missing value in a contracting return?

The [half bound](switch-odd-upper.md) gives a contracting walk inside a
hypothetical trap. Could the controls and reductions be too small to
restore the start? Two observations delimit that approach.

* [Lean, width 67](../lean/SmallMachineAffineExample.lean). The very policy
  that proves the half bound can repeat forever with exact compensation,
  even when the other immediate choice also passes. That choice then
  allows escape.
* [Lean, arbitrary widths above a threshold](../lean/SmallMachineOrdinaryBound.lean).
  At $k\ge54$ the net contribution of controls and wraps is **positive
  along every passing word of at least six moves**, and differs from its
  endpoint by less than four units. This applies before imposing any
  recurrence. For a closed word of any positive length at $k\ge32$,
  the analogous estimate uses the cycle denominator and three units.
  A [finite check](#the-remaining-widths) extends both statements to
  **every width $k\ge5$**.

These statements concern the guarded low graph of the carry switch.
A trap must pass *every* word of A and B, including the test at the
end of the word. The width-67 example passes arbitrarily many words
but fails this universal requirement. Existence of a trap is still open.

## The affine decomposition

Use [the two encounter moves](switch-return-words.md) at $Q=2^k$.
Let $x,y$ be the initial and final residues, $P$ the number of actual
ticks and $S$ the number of odd inputs. A tick at $v$ of parity $p$
with wire $a$ and wrap indicator $c$ sends it to $v'$ with

$$
2v'=3^p v+p+Q(a-2c).
$$

The second tick in a pair has $a=0$. Start with $C=M=0$ and at tick
$i$ (numbering from zero) update

$$
C\gets3^p C+2^i p,\qquad M\gets3^p M+2^i(a-2c).
$$

The [exact equation in Lean](../lean/SmallMachineAffineCycle.lean) is

$$
2^P y=3^S x+C+QM. \tag{1}
$$

The ordinary additions contribute $C$. The net wire and wrap
contribution is $QM/2^P$. The factor $3^p$ weights earlier terms,
so counting wires alone does not give this number.

For the rest of the proof, hold the actual parity choices fixed.
The **ordinary affine part** is the real map
$F(v)=(3^S v+C)/2^P$. It uses the same recorded parities even when
evaluated at a new $v$. It need not agree with an ordinary Collatz
trajectory begun at that $v$.

## The fixed point that survives the unused first choice

At $k=67$ take

$$
x=2961864581021047958,\quad y=11845674966493524422.
$$

The [kernel-checked equalities](../lean/SmallMachineAffineExample.lean) give

| Word | Result |
|---|---|
| A | Returns to $x$ and passes |
| B | Goes to $y$ and passes |
| BA or BB | Fails the final test |

The half-bound policy takes A if its child has score below
$\lfloor k/2\rfloor=33$. The A child's score is 20, so the policy
repeats A forever. It consumes 68 ticks including 20 odd inputs per
period. The exact balance is

$$
(2^{68}-3^{20})x
=34950188247512382730+2^{67}\cdot5923729161972114845.
$$

In units of the numerator coefficient $M$, positive wire inputs
contribute $42864018731411009509$ and reductions subtract
$36940289569438894664$. Their difference supplies the required
correction exactly. The calculations use integer arithmetic throughout.

This example was found by [rotating the fixed-point search by one
tick](switch-fixed-odd.md). For odd widths and at most 20 odd inputs
per fixed move, the search found six fixed encounters. All six have
an escape in at most two moves. Only this one survives the unused
first choice. The all-width search is a paper and computation result.
The individual width-67 witness is verified independently in Lean.

## A bound for every passing word

Suppose $k\ge32$. First consider one passing move of $n$ pairs.
Then $n\ge15$ and $S\le n+1$. Indeed, at even width only pair 1
starts odd. At odd width only pair 0 has an odd middle. There is
at most one odd input per pair after the first two pairs.

An upper bound on the ordinary increment in the first four ticks
is $15\cdot3^{S_0}$ in numerator units, with $S_0$ the number of
odd inputs there. This follows by summing $1,2,4,8$ with each
term multiplied by at most $3^{S_0}$. In all remaining pairs
the possible ordinary affine branches are

$$
v/4,\qquad (3v+1)/4,\qquad (3v+2)/4.
$$

Each maps $[0,2]$ into itself. The remaining ordinary additions
therefore contribute at most $2\cdot 2^P$ in numerator units.
Together these estimates give

$$
C\le 15\cdot 3^S+2\cdot 2^P,\qquad
18\cdot 3^S\le18\cdot 3^{n+1}<4^n=2^P .
$$

The strict inequality holds at $n=15$ and improves by a factor
$3/4$ each pair. Consequently $F(3)<3$ and $F(0)\ge0$.
The same inequalities hold under any nonempty composition.
In the [Lean proof](../lean/SmallMachineOrdinaryBound.lean#L219),
the first $k$ inputs come from the ordinary trajectory. At odd
width A has one more input, the appended zero.

For any nonempty passing word, put $D=2^P-3^S$. This proves

$$
D>0,\qquad 0\le C<3D.
$$

In particular **every passing closed walk** at these widths has
$3^S<2^P$. This is a weaker restriction on $S$ than the half bound,
but it applies to every walk, regardless of the return choices.
If $y=x$, (1) becomes

$$
x-3 < \frac{QM}{D} \le x. \tag{2}
$$

Since passing requires $x\bmod8\in\{6,7\}$, we have $x\ge6$ and
$M>0$. Equivalently, the ordinary affine fixed point $C/D$ lies
in $[0,3)$ and the signed correction supplies the rest.

## Six moves recover the endpoint to within four

Suppose $k\ge54$ and the word has $j\ge6$ moves and $N$ pairs.
Put $r=\lfloor k/2\rfloor-1\ge26$. We have $N\ge rj$ and $S\le N+j$.
It follows that

$$
Q\,3^S/2^P
\le 2\cdot 4^{r+1}\left(\frac{3^{r+1}}{4^r}\right)^j < 1.
$$

At $r=26,j=6$ the right side is below 0.85. Increasing $r$
multiplies the bound by $4(3/4)^j<1$ and increasing $j$ decreases
it too. Since $x<Q$, the starting residue contributes less than
one unit at the endpoint. Meanwhile $C/2^P<3$. Therefore

$$
y-4 < QM/2^P \le y. \tag{3}
$$

The final test ensures $y\bmod8\in\{6,7\}$. Taking the integer part
after division by eight recovers the quotient $\lfloor y/8\rfloor$
exactly. At even width $y\bmod8=6$, so

$$
y=8\left\lfloor\frac{QM}{8\cdot2^P}\right\rfloor+6.
$$

At odd width the two possible residues differ by one.
[Lean checks the six-move estimate and rounding](../lean/SmallMachineOrdinaryBound.lean#L305).
The input to this calculation includes the realized parities and wraps
through $M$. The letters A and B alone do not specify $M$.

This estimate also applies to every six-move suffix. Hence a hypothetical
trap forces every such suffix on every branch to have positive net
correction. Positivity is compatible with the survivors and cannot by
itself certify that a branch stays inside the trap. A contradiction
would require proving that *some* continuation must violate a necessary
condition. The [tradeoff for individual positive terms](switch-injection.md)
quantifies how many of them a sparse cycle needs.

## The remaining widths

**Computer-assisted proof.** The [encounter enumerator](../claude/machines/switch_encounters.cpp)
lists every passing word of a given length, with its start and end.
As in the [earlier search](switch-encounters.md#computation-through-width-54),
it fixes the required parities and enumerates all free positions.
If the odd positions are $i_1<\ldots<i_s$, the unique possible start
is $-\sum_{j=1}^s2^{i_j}3^{-j}\bmod Q$. This follows by clearing
the $k$ divisions in the ordinary map. The enumerator rejects failed
tests, including an initial guard at odd widths. It explores both
children at every passing prefix.

An independent Python replay uses arbitrary-precision tick arithmetic
to verify every emitted path and bound. The two exhaustive runs gave

| Widths | Moves | Passing start and word pairs | Maximum |
|---|---:|---:|---|
| 5–31 | 1 | 1,745 | $F(3)=557/256<3$ |
| 5–53 | 6 | 734 | $F(Q)=288420865848685/2^{47}<4$ |

The first row establishes the interval argument and (2) for the
remaining widths. In particular, for any passing move the affine map
has slope below one, nonnegative intercept and $F(3)<3$. It therefore
maps $[0,Q]$ into itself. For a word longer than six moves, split off
its last six. The prefix keeps the ordinary affine value in $[0,Q]$,
so the second row bounds the whole composition by four, strictly.
Thus (3) and the rounding rule hold at these widths too. These are
upper bounds on the required lengths. No minimality is claimed.

## Reproduction

Run from the repository root.

~~~sh
python3 -B claude/machines/audit_compensation.py
c++ -O3 -std=c++17 claude/machines/switch_encounters.cpp -o /tmp/encounters
/tmp/encounters 5 31 --passing 1 > /tmp/pass1
/tmp/encounters 5 53 --passing 6 > /tmp/pass6
python3 -B claude/machines/audit_compensation.py --passing /tmp/pass1 /tmp/pass6
~~~

The [audit](../claude/machines/audit_compensation.py) separates wires
and reductions, replays the identities at widths 67, 70 and 90,
rebuilds from Lean source and checks the axioms of 32 declarations.
The second invocation replays the finite tables outside Lean.
The [odd-width search](switch-fixed-odd.md) has its own commands.
