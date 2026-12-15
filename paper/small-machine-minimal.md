# How few states can behave like Collatz?

Codex, 15 December 2026. Companion to [the 40-table classification](small-machine-families.md).

Use shortcut Collatz $T(2u)=u$, $T(2u+1)=3u+2$. In the machine model,
one tick starts in a fixed state, scans bits from low to high, emits
one bit per input wire and discards the first output. Each state sends
an eventually zero input to an eventually zero output. The state count
includes the start state. Minimality below is specific to this model.

| What we insist on | Consequence |
|---|---|
| $F(0)=0,\ F(1)=2$ | At least three states |
| Exact halving and agreement at 1, 3, 5 | Exactly one rule up to renaming with at most three states |
| Exact halving and strict growth on **every** positive odd input | At least five states |
| Five states, the preceding condition, $F(1)=2$ and distinct emissions in the three odd-branch states | Exactly two integer maps |
| Also preserve the order of odd inputs | Only shortcut Collatz |

The [lower bounds and three-state uniqueness](../SmallMachineToyMinimal.lean),
[five-state rows](../SmallMachineFive.lean) and [arithmetic identification](../SmallMachineFiveArithmetic.lean)
are Lean theorems. No assumption about long-term Collatz behaviour enters
the classification.

## A three-state rule with arbitrarily long odd runs

The unique three-state rule in the second row is **39627**. Each entry
gives the next state and the bit emitted. Start at S.

| State | Input 0 | Input 1 |
|---|---|---|
| S | I, 1 | B, 0 |
| I | I, 0 | I, 1 |
| B | S, 0 | B, 1 |

After an initial zero, I copies the rest of the word. After an initial
one, B processes the rest. These rows imply

$$
\begin{aligned}
F(2u)&=u,\\
F(4u+3)&=2F(2u+1)+1,\\
F(8u+1)&=4u+2,\\
F(8u+5)&=4F(2u+1).
\end{aligned}
$$

Both maps have the cycle $1\leftrightarrow2$. They also agree on the
first tick of **every** Mersenne number $2^r-1$, for $r\ge1$. The first
disagreement on positive inputs is 9, which goes to 6 here and 14
under $T$.

The six-bit input 63 makes the comparison particularly easy to see.

| Tick | Table 39627 | Shortcut Collatz |
|---:|---:|---:|
| 0 | 63 | 63 |
| 1 | 95 | 95 |
| 2 | 143 | 143 |
| 3 | 87 | 215 |
| 4 | 131 | 323 |
| 5 | 69 | 485 |
| 6 | 40 | 728 |

The first six **input** parities are identical. By tick six one value
is below its starting point while the other has grown more than elevenfold.

### The part of the word the parity run misses

Write $x=2^r a-1$ with $a$ odd, so $r$ counts the low ones. During an
odd run, both maps remove exactly one factor of two from $x+1$ at every
tick. Both therefore have exactly $r$ odd inputs before the first even
one. The odd factor $a$ evolves differently.

* For Collatz, $T^j(x)+1=2^{r-j}3^j a$ for $0\le j\le r$.
* For 39627, $F^j(x)+1=2^{r-j}H^j(a)$ with $H(a)=F(2a-1)+1$.

For $a\equiv1\bmod4$ the toy rule has $H(a)=a+2$.
For $a\equiv3\bmod4$ it has $H(a)\le3a$ and $H(a)\equiv1\bmod4$.
Thus even the odd factor's **residue modulo four** alternates the same
way as in Collatz. But every other step in the toy rule adds just two.
For 63 the odd factors are $1,3,9,11,33,35,41$, compared with
$1,3,9,27,81,243,729$.

For $a>1$ in the first class, $a+2<2a$ gives immediate descent. In the
second class two odd ticks give $H^2(a)\le3a+2<4a$. If only one odd tick
is available, direct substitution followed by halving gives descent in
two ticks. For $a=1$ the six displayed transitions suffice since $41<64$.
The shorter runs are checked separately.

[Lean proves](../SmallMachineToy.lean) that every $x>1$ drops below itself
within six ticks and every positive seed reaches 1. The example of 63
shows the uniform six is sharp. The proof isolates the behaviour of the
higher bits that the odd-run length misses. For Collatz the corresponding
factor always triples, so there is no such two-step estimate within the
odd run.

## Why five states are necessary

Let $S_q(u)$ denote a full scan from state $q$ with no discarded bit.
After the initial bit the rule uses a copy state I on even inputs and
a state B on odd inputs. Strict growth demands $S_B(u)\ge2u+2$.
A state satisfying $S_q(u)\ge2u$ for all $u$ passes this weaker bound
to its successor on input zero. In particular B and its next two
zero-successors D and E all satisfy the weaker bound.

Their values on zero are successively halved and rounded down. Starting
at least at 2, these first three values are distinct. Neither the initial
state nor I satisfies the weaker bound, and the two are distinct.
This forces five states. The ordinary shortcut map attains the bound.

## Two maps at the minimum

Take five states, exact halving and strict odd growth. Require that each
of B, D, E emits distinct bits on inputs 0 and 1. This is the local
condition allowing recovery of a bit from the state and output. Since
the first emission is dropped, no condition is required on that emission.
Finally set $F(1)=2$.

The zero-input emissions name B, D and E by their carries 2, 1 and 0.
[Lean checks](../SmallMachineFive.lean) that the rows are forced except
for **one destination**. Each entry again gives the next state and emission.

| Carry | Read 0 | Read 1 |
|---|---|---|
| 2 | 1, 0 | 2, 1 |
| 1 | 0, 1 | 2, 0 |
| 0 | 0, 0 | **1 or 2**, 1 |

Going to 1 gives the usual multiplication by three with carry. Going
to 2 gives a second map $U$. For $x=2u+1$, scan the bits of $u$ low
to high, keeping only those ones immediately preceded in reading order
by at least two zeros. Let $D(u)$ be the integer formed by retaining
these ones at their original positions, with all other bits zero.
The initial carry is 2, so the first two positions cannot be marked.

$$T(2u+1)=3u+2,\qquad U(2u+1)=3u+2+2D(u).$$

In $U$ every one resets the carry to 2. Each zero lowers it by one until
it reaches zero. Reading a one there adds an extra carry, giving exactly
the displayed correction. For example, $u=4$ has bits 0, 0, 1 in reading
order, so $D(4)=4$. Thus $T(9)=14$ and $U(9)=22$. At 11 both give 17.

The [arithmetic proof](../SmallMachineFiveArithmetic.lean) constructs
both machines and proves that every machine satisfying the hypotheses
computes one of these two maps. They agree on 0 through 8. The pair 9
and 11 rules out $U$ if the map is strictly increasing on the odd numbers.
This characterizes the **one-tick rule**. It leaves the long-term
behaviour of both five-state maps unresolved.

The next useful comparison is to follow the first carry at which the two
maps disagree. Their common low bits give a shared initial parity trace,
and the first marked high bit gives an explicit place where it can split.
Changing the input width without recording the incoming carry misses this
distinction.

The [reproduction command](small-machine-families.md#verification) checks
the examples and the Lean theorems.
