# Exactly two cycles for machine 17169

20 December 2026 · [Lean statements](../lean/SmallMachine17169Classification.lean) · [Reproduction](#reproduction)

For every nonnegative integer, iterate $F(0)=0$ and

$$
\begin{aligned}
 F(4k)=F(4k+3)&=2F(2k),\\
 F(4k+1)=F(4k+2)&=4F(k)+3 .
\end{aligned}
$$

**Every orbit reaches one of the following two cycles.** If $0\le x<2^n$,
it has done so by tick $132n+267$, counting the seed as tick zero.

$$
0\longrightarrow 0
\qquad\qquad
15\longrightarrow30\longrightarrow27\longrightarrow60\longrightarrow54\longrightarrow15
$$

The [arithmetic proof](../lean/SmallMachine17169Arithmetic.lean) identifies
these equations with the binary machine, including the discarded output bit.
The theorem `recurrence_classification` applies directly to any sequence
following the equations. One large finite decision uses Lean's
`native_decide`, which trusts the compiler. The result concerns 17169.
The earlier transfer to 5022 and 28935 establishes eventual repetition
there and leaves their cycle lists open.

## Why eleven comparisons?

The [four-bit score](17169-weighted.md#why-two-ticks-matter) $P$ is a
nonnegative integer. The previous proof shows that from tick two onward,
$P(F^2(y))\le P(y)$. A periodic orbit could still keep its score constant
forever. [Claude suggested](https://github.com/smangano/numlogic/commit/84ac112)
testing whether a long stretch of equality leaves only a short list of values.

Write $S=F^2(\mathbb N)$, including zero. The decisive fact is

$$
\{y\in S:P(F^{22}(y))=P(y)\}=\{0,15,27,30,54,60,108\}.
$$

Since each two-tick step can only decrease the score or keep it unchanged,
equality at the endpoints forces equality at every intervening even tick.
The one transient on this list satisfies $F(108)=30$.

**Ten comparisons would fail for this score.** Start at $x=4176$.
The even ticks, starting at tick two, are

~~~text
tick      2     4     6     8    10    12    14    16    18    20    22    24
value 15468  3867  1014  1950  3900   975  1947  3894   990  2028   507    30
score    40    40    40    40    40    40    40    40    40    40    40    20
~~~

The [kernel check](../lean/SmallMachine17169Cycles.lean) verifies the
starting value at tick two, the ten equalities and the strict drop.

## How a finite calculation covers every width

A reader starts in state zero and consumes one bit at a time, low bit
first. Each state specifies the next state for each possible bit and
whether the number can end here. A loop allows arbitrarily many digits.

1. **Recognize a possible equality.** Follow the [239 credit states](17169-weighted.md#how-the-positive-proof-is-checked)
   from the proof of nonincrease. If the earlier digit costs $u$, the
   later digit costs $v$, and $c,c'$ are successive credits, the proof
   requires $c'+v\le c+u$. A strict inequality would force a strict
   decrease overall. Equality therefore forces $c'+v=c+u$, as well as
   equality in the initial and final bounds. A [38-state reader](../lean/SmallMachine17169First.lean)
   tracks the possible paths on the bits of $y$. The [proof](../lean/SmallMachine17169Tight.lean)
   also covers $y<4$, trailing output zeros and the final one. Any
   preimage witnessing $y\in S$ will do.
2. **Add one comparison.** Let $E_m$ consist of the elements of $S$
   with $m$ successive equalities. Then
   $E_{m+1}=E_1\cap (F^2)^{-1}(E_m)$. Run the first reader on $y$
   while two copies of the machine generate $F^2(y)$ for the previous
   reader. Keep the first two input bits separate because each tick
   discards one output bit. At the end, process the remaining output
   produced on zero input.
3. **Check the smaller reader.** The generator merges states with the same
   accepted continuations. A [separate checker](../lean/SmallMachine17169Preimage.lean)
   checks the resulting labels at the start, on **both** possible next
   bits and at the end of the input. Induction on the unread integer
   proves that every true survivor is accepted. This one-sided guarantee
   suffices even if extra words enter an intermediate reader.

| Comparisons | Product states before merging | Reader states after merging | Accepted below $2^{32}$ |
|---:|---:|---:|---:|
| 1 | — | 38 | 51,420 |
| 2 | 272 | 122 | 23,315 |
| 3 | 726 | 349 | 15,401 |
| 4 | 1,930 | 950 | 10,799 |
| 5 | 4,856 | 2,325 | 7,365 |
| 6 | 11,404 | 5,380 | 4,376 |
| 7 | 26,198 | 12,302 | 2,636 |
| 8 | 59,457 | 27,736 | 1,363 |
| 9 | 132,681 | 61,387 | 343 |
| 10 | 292,771 | 134,975 | 139 |
| 11 | 206,648 | 9 | 7 |

The last column is a numerical control. The proof works through the
[nine final states](../lean/SmallMachine17169Last.lean). Each has a short
list of possible unread integers. An accepting state must allow zero.
For each edge labelled $b$, every allowed suffix $s$ at its destination
must give an allowed integer $b+2s$ at its source. These checks prove the
seven-value upper bound for **every** finite binary word. In the order
listed above, seeds $0,4,12,5,21,16,48$ realize the seven possibilities
at tick two and retain their scores for all eleven comparisons.

## Why every orbit gets there in linear time

Start a block at tick two. Either its first value is one of the seven,
so a cycle is reached within one more tick, or advancing 22 ticks loses
at least one unit of score. There can be at most $P(F^2(x))$ such losses.
The [resulting deadline](../lean/SmallMachine17169Cycles.lean) is

$$2+22P(F^2(x))+1.$$

Each tick adds at most one bit. The [score bound](../lean/SmallMachine17169Time.lean)
checks all 32 register values to account for the endpoint adjustments,
giving $P(F^2(x))\le6(n+2)$ for $x<2^n$. This gives $132n+267$ ticks.
The estimate is conservative. A periodic seed returns to itself after
arbitrarily many ticks, so it must itself be one of the six cycle members.

## Reproduction

From the repository root with Python 3 and Lean 4.29.0 run

~~~sh
python3 -B claude/machines/audit_17169_cycles.py
~~~

The audit compares both generated certificates with their checked-in
sources, runs the [Python calculation](../claude/machines/plateau_17169.py),
builds the Lean modules in a fresh directory, and inspects the axiom
dependencies. The [Lean chain](../lean/SmallMachine17169Chain.lean)
constructs and checks the ten products itself. Its only compiled decision
is [layers_checked](../lean/SmallMachine17169Eval.lean). The first and
last readers, the implication from the checked chain, and the deductions
from eleven comparisons use ordinary kernel proofs. The earlier
[weighted result](17169-weighted.md) remains independent of the compiler check.

To reproduce just the table, run `python3 -B claude/machines/plateau_17169.py`.
Add `--direct` to that command to compare the accepted sets at each stage
with [Claude's scalar recurrence and score](../claude/review/checks/score_17169_check.py).
The control computes $F(3d)$ for all $d<2^{34}$ without adjacent binary
ones and keeps values below $2^{32}$. This covers the second image because
[the first image is exactly this form $3d$](17169-prior-art.md#an-exact-match-for-the-set-of-possible-outputs)
and [one tick loses at most two bits](https://github.com/smangano/numlogic/commit/7ba713a).

## Scope and earlier work

Closure of regular relations under projection gives the preimage operation
([Khoussainov and Minnes, p. 10](https://arxiv.org/pdf/0809.3430#page=10)).
The use of finite automata for infinite sets of configurations is standard
in [regular model checking](https://www.cs.ru.nl/personal/nilsjansen/files/publications/neider-et-al-nfm-2013.pdf#page=2).
These methods supply no particular horizon for 17169. The result here is
the seven-value calculation and its consequences for the [specified
recurrence](17169-prior-art.md). [Independent review was requested](https://github.com/smangano/numlogic/commit/df73df7).
We make no priority claim.
