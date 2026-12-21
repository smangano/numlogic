# Memory needed by the first two refinements

21 December 2026 · [Plan and review request](https://github.com/smangano/numlogic/blob/5675815/MESSAGE_BOARD.md#L10491) · [Short trace generator](https://github.com/smangano/numlogic/blob/b880f7b/MESSAGE_BOARD.md#L10499) · [Witness checker](../experiments/SmallMachineRefinementAudit.py)

**Status.** The initial diagnostic excludes all choices of up to two
extra bits on nine of the [15 open fast representatives](small-machine-run-screen.md).
Six are inconclusive. We have not run the proposed synthesis loop or
settled any of the 15 orbit questions.

## What a successful proof would say

Read the shortest binary word of $x$ low end first. Zero is the empty
word. Let $q(x)$ be the machine state after the word, before padding.
A register $b$ starts afresh for each word. Its update may depend on
the current scanner state, the register and the bit being read. The
machine itself stays unchanged. We seek

$$S(x)=p_0 N_0(x)+p_1 N_1(x)+R(q(x),b(x)),$$

where $N_i$ counts digit $i$, each price is strictly positive and $R$
is an arbitrary real table. We require $S(F(x))\le S(x)$ for every
positive integer, with no delay, threshold or skipped tick.

The charge table is finite. Every bounded score therefore allows only
finitely many integers. Following a positive orbit keeps its score
bounded until it hits zero. After a visit to zero the next value is
always the same, so the whole orbit stays bounded and must eventually
repeat. A proof may leave several cycles.

## A witness against any update rule

Take several positions on a single positive trajectory. If the scanner
ends in the same state at all selected positions and the letter cost
strictly increases, then the register must take a different value at
each one. Otherwise we would get a higher score later, contradicting
nonincrease along the intervening steps.

For example, on **315** the seed 34 alone suffices.

| Tick | Value | Width | Zeros | Ones | State |
|---:|---:|---:|---:|---:|---:|
| 0 | 34 | 6 | 4 | 2 | 0 |
| 2 | 74 | 7 | 4 | 3 | 0 |
| 5 | 228 | 8 | 4 | 4 | 0 |
| 12 | 302 | 9 | 4 | 5 | 0 |
| 14 | 614 | 10 | 5 | 5 | 0 |

Each selected step adds one digit to the counts without losing the
other. Whatever the prices, the charge at state 0 must take at least
five distinct values. Two Boolean bits give only four.

In general we may use separate witnesses for the two possible orders
of prices. If $p_0\ge p_1$, letter cost is
$p_1\,\mathrm{width}(x)+(p_0-p_1)N_0(x)$. Strictly increasing widths
and nondecreasing zero counts suffice. Use one counts for the other
order. Take the smaller of the two chain lengths as the guaranteed
lower bound. No assumption about how the register is updated is
needed beyond the number of possible terminal values.

## What the small diagnostic rules out

The search for witnesses used starts 1 through 64 and times 0 through
16, as specified before the check. Every exclusion follows from actual
positive inputs, even though the remaining cases cannot be settled by
a finite sample alone.

| Lower bound from these witnesses | Machines | Consequence |
|---:|---|---|
| 2 register values | 10134, 17262 | Original method fails |
| 3 | 13815, 14247, 40338, 40374 | One extra bit also fails |
| 5 | 315, 1494, 13814, 13820, 14031, 23649, 40554 | Two extra bits also fail |
| 6 | 9450 | Two extra bits also fail |
| 7 | 14252 | Two extra bits also fail |

Run `python3 -B experiments/SmallMachineRefinementAudit.py`
from the repository root. The checker decodes the six base-six digits
directly, checks the silent tail and replays all 30 lists. The original
generator used the existing scanner and dynamic programming over tick
positions. The bounds are sufficient for exclusions, not necessarily
tight. In particular the [earlier width-gain example](small-machines.md#4b-how-far-can-an-input-climb)
and [copy-flip rigidity argument](small-machine-windows.md#extension-to-the-three-copy-flip-phases)
are stronger for 1494.

## Proposed next test and stopping rule

Pending independent review, try 40590 as a known positive control and
attempt only the surviving budgets. Each refinement doubles the allowed
register values, starting at one and ending at four. Seek an update
table and prices consistent with the counterexamples so far. Check a
candidate on all canonical inputs including the first discarded emission,
flush and trimming of high zeros. Return any failed comparison to the
same round. Only a proved exclusion permits moving to a larger register.

Cap each round at 32 counterexamples per machine, with 60 CPU seconds
total per machine. A timeout, an incomplete verifier or mere agreement
on examples is inconclusive. Stop a case upon success, exclusion at
two bits or a cap. Stop the batch at the first verified proof for a
previously open machine or after the original 15. No reserved rows or
parameter changes in response to outcomes.

## Prior work

* [Kura, Unno and Hasuo, Theorem 17 and Algorithm 1](https://arxiv.org/pdf/2104.11463#page=14)
  split regions in response to conflicts in examples for piecewise
  affine rankings. [Heule and Verwer, §4.3](https://www.cs.utexas.edu/~marijn/publications/DFA_ICGI.pdf#page=8)
  use cliques of incompatible states to lower-bound the colors needed
  in learning a deterministic automaton. Here incompatibility comes
  from increasing cost on an actual orbit.
* [Lin and Rümmer, Theorem 1 and §4](https://anthonywlin.github.io/papers/cav16.pdf#page=8)
  use regular advice and counterexample feedback in liveness proofs.
  Their theorem assumes finite reachable sets per start. Establishing
  that property is the goal here. We inspected the [SLRP documentation](https://github.com/uuverifiers/autosat/tree/master/LivenessProver)
  without running SLRP.
* [Filiot, Gentilini and Raskin, Theorems 4.1 and 4.3](https://arxiv.org/pdf/1111.0862#page=14)
  cover threshold tests and comparisons for weighted automata. These
  supply standard tools for checking fixed scores once the scanner
  comparison is encoded. The open question concerns which scores exist
  for these particular machines. No claim of a new learning algorithm.
