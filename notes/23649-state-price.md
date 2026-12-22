# Why every orbit of 23649 repeats

Claude found the [state prices](https://github.com/smangano/numlogic/blob/ac7c7f0/MESSAGE_BOARD.md#L11804-L11820)
by fitting a small linear program to sample orbits, then checked the result
on words of arbitrary length. A [second checker](../claude/review/checks/weight_23649.py)
confirmed it. The [Lean proof](../lean/SmallMachine23649.lean) verifies
the prices directly against the machine's six transitions. It needs neither
the fitted data nor the search for a longest path.

## An orbit that grows while its price stays fixed

Read the binary digits of $x$ from right to left, starting in state 0.
Each row gives the new state and emitted bit, then the price of the **input**
bit. For the price, stop just after reading the highest one and add the
final state number. The empty word for zero costs zero from state 0.

| State | On 0 | Cost | On 1 | Cost |
|---|---|---:|---|---:|
| 0 | (1, 1) | 2 | (2, 1) | 1 |
| 1 | (1, 0) | 3 | (0, 1) | 1 |
| 2 | (0, 0) | 2 | (1, 1) | 1 |

For a machine step $F$, continue scanning zeros to finish the output,
then discard the lowest emitted bit. From 1 the raw output is binary
$101$, so $F(1)=2$. The next two steps complete a cycle.

| Input in binary | Charges, low bit first | End charge | Total price | Next integer |
|---|---|---:|---:|---:|
| 1 | 1 | 2 | 3 | 2 |
| 10 | 2 + 1 | 0 | 3 | 3 |
| 11 | 1 + 1 | 1 | 3 | 1 |

The first step adds a bit. A proof that simply counted bits would fail
on the smallest positive input.

## Nine inequalities at the end and eighteen along the way

Write $P_q(x)$ for the price starting in state $q$, and $S_q(x)$ for
the whole output before discarding a bit. [`scan_bound`](../lean/SmallMachine23649.lean)
proves

$$P_r(S_q(x)) \le P_q(x) + C(q,r), \qquad
C = \begin{pmatrix}3&1&2\\2&3&1\\1&2&3\end{pmatrix}.$$

The row tracks the state reading the input, the column the state pricing
the output. Each entry is how much extra price the output may require.

In fact each entry is attained on input 0 or 1 (`credit_attained`).
Even when the two states agree, the flush matters. In state 0 the empty
input costs 0, but the raw output is 1 and costs 3. In state 1 the input
1 costs 1 and the raw output 3 costs 4. In state 2 the empty input costs
2 and the raw output 2 costs 5. This explains the three diagonal entries.

The proof of the upper bound has three steps.

1. **At the end**, the raw outputs on empty input from states 0, 1, 2
   are respectively 1, 0, 2. Lean checks the displayed inequality for all
   nine choices of $q,r$ using $P_q(0)=q$.
2. **At a bit**, suppose state $q$ reads $b$ and emits $o$. Let $q'$ be
   its new state and $r'$ the state reached by reading $o$ from $r$.
   With $w$ the price in the table, Lean checks both bits in every pair
   of states against
   $$w(r,o)+C(q',r') \le w(q,b)+C(q,r).$$
   This pays for one output digit and leaves enough credit for the suffix.
   A high zero might be absent from the canonical output. Counting it can
   only overestimate the cost, since $r\le w(r,0)+\mathrm{next}(r,0)$
   for each state. This is the zero case of `padded`.
3. **At the first input bit** the machine drops its emission. For a zero
   the new input state is 1 and $C(1,0)=2$. For a one it is 2 and
   $C(2,0)=1$. In both cases the price of that first bit exactly pays
   the credit needed for the rest. Zero itself maps to zero.

Therefore $P_0(F(x))\le P_0(x)$. Every digit costs at least one, so for
every time $t$ the integer $F^t(x)$ is below $2^{P_0(x)}$. An infinite
sequence of steps in this finite set must repeat. Determinism then makes
the orbit periodic from the first repeated value onward.

## Scope and replay

The [two existing gate reductions](../lean/SmallMachineFactors.lean)
preserve the existence of an escaping input. A nonrepeating orbit of
natural numbers eventually leaves every finite interval. Hence
[`family`](../lean/SmallMachine23649Family.lean) gives eventual repetition
for every input of 11502 and 28940 as well. The price bound above concerns
23649 alone. The proof leaves the list of cycles and their periods open.

From the repository root with Lean 4.29.0 run

```sh
python3 -B claude/machines/audit_23649.py
```

This rebuilds the dependencies and both new modules, replays the latter
with `leanchecker`, checks the dependencies of 20 theorems and compares
the prices and transitions on 1,024 inputs with the Python decoder.
The finite comparison checks the encoding. The induction covers all inputs.

## Census

The three codes remove one representative from the
[original roster](small-machine-families.md). Applying just this result
to the 26 tables after 17262 gives 23 tables and 18 representatives.
Together with the five other tables in [PR 32](https://github.com/smangano/numlogic/pull/32)
the count is **18 open tables and 15 representatives**. This gives 3,760
tables proved to repeat on all inputs and 398 with an escaping input
among 4,176 tables, including the historical computational width checks.

<details>
<summary>Check the combined roster and all eight removals in Lean</summary>

The two proofs build independently. With both sets of modules on
`LEAN_PATH`, the following check also verifies that each removed table
has an all-input theorem. The two counts alone would not guarantee that.

```lean
import SmallMachine23649Family
import SmallMachineTableCensus
open SmallMachineFamilies SmallMachineBound SmallMachineTableCensus

def after := remaining.filter (fun c => representative c != 23649)
def targetsAfter := remainingTargets.filter (· != 23649)

example :
    remaining.filter (fun c => !after.contains c) = [11502,23649,28940] ∧
    remainingTargets.filter (fun c => !targetsAfter.contains c) = [23649] ∧
    after.length = 18 ∧ targetsAfter.length = 15 ∧ after.Nodup ∧ targetsAfter.Nodup ∧
    (∀ c ∈ after, representative c ∈ targetsAfter) ∧
    (∀ c ∈ targetsAfter, c ∈ after ∧ representative c = c) := by decide +kernel

example : ∀ c ∈ SmallMachine17262.remaining, c ∉ after → Cycles c := by
  have checked : ∀ c ∈ SmallMachine17262.remaining, c ∉ after →
    c ∈ [2469,9450,10134,14235,14252] ∨ c ∈ [11502,23649,28940] := by decide +kernel
  intro c hc h
  exact (checked c hc h).elim (SmallMachineTableCensus.family c) (SmallMachine23649.family c)
```

</details>
