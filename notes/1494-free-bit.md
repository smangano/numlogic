# What if we can change the lowest bit of 1494 at every tick?

[Pair experiment](1494-six-bit-pairs.md) · [Claude’s proposed split](https://github.com/smangano/numlogic/commit/2117816) · [Review and all-cut observation](https://github.com/smangano/numlogic/commit/8bb906a) · [Replay](../experiments/rigidity1494/free_bit.py)

**Open.** Start at 2. Before each tick we may leave the low bit alone or flip it. Can we reach arbitrarily large integers? Lean verifies a **116-bit** endpoint and an exact test for extending a path by one bit. The same test can fail on every extension the next time around.

**Follow-up.** [Replaying the witness as 114 successive lifts](1494-repeated-lifts.md) reveals 23 rounds of the same wait pattern and a specific obstruction to one more lift.

There is a reason to care about either answer.

* **If bounded**, every ordinary orbit of 1494 eventually repeats. One constant bounds the number of bits any seed can gain, regardless of how wide it was to start with.
* **If unbounded**, a deterministic safety proof reading the low bits first cannot forget everything at **any** positive cut, regardless of its finite ceiling. This forces at least two states there. It gives neither a growing lower bound on the state count nor a divergent ordinary orbit.

## One control bit and two successors

Write the current integer as $x=2y+b$. We replace $b$ before the tick. Let $S_q$ be the full scan from state $q$ including the zero tail, and put $g_q(y)=\lfloor S_q(y)/2\rfloor$. The real tick drops the first emission, so the new **whole** integer is $S_A(y)$ for choice 0 and $S_B(y)$ for choice 1. The new **high part** is $g_A(y)$ or $g_B(y)$ respectively. These two high parts have opposite parity. The initial high part is 1.

The ordinary orbit from 2 begins $2,7,14,29,5,1,3,0$. In the controlled problem, choosing 0 at the second tick changes 7 to 6 and the next integer is 1. Both choices remain available at each later tick. In particular the high parts can go from 1 to 0 and back to 1, so starting at either high part gives the same reachable set $R$.

## How one seed controls all starting widths

The next-state table gives $g_C(y)=g_A(y)$ on even $y$ and $g_C(y)=g_B(y)$ on odd $y$. The output bit at which the scans might disagree has already been dropped. At any fixed bit position $k$, the scan arriving from below is in A, B or C. Thus deleting $k$ more low bits from each high part gives another path under the two choices. The choice can change after projection. See [Step.project and project_tick](../lean/SmallMachine1494Free.lean).

For a start below $2^n$, the part above the low $n$ bits starts at zero. We can even rewrite all $n$ low bits between ticks. The high part is still in $R$ at every tick. Hence

$$
R\subseteq[0,2^d)\quad\Longrightarrow\quad
\forall n,t\in\mathbb N,\ \forall x<2^n,\quad F^t(x)<2^{n+d}.
$$

Here $F$ denotes the ordinary tick. A bounded orbit in the nonnegative integers repeats by determinism. The same projection shows that unbounded growth with **any** fixed pair of exchangeable prefixes from any fixed start would imply unbounded control from 2. The converse for a specified pair is open. Lean proves these implications in [ordinary_bound, ordinary_repeats and transfer](../lean/SmallMachine1494Free.lean).

## The exact cost of forgetting the whole low word

A safety reader accepts every required start, accepts the ordinary successor of each accepted integer and rejects integers at or above $2^c$. Its state at a cut is a message to the reader of the rest of the word. Position and width are available, and the rest of the reader has unrestricted memory. If two prefixes have the same state, they must give identical answers for every common higher part. [Reach.forces](../lean/SmallMachine1494Exchange.lean) proves the general pair argument. A path using ticks and those exchanges from a seed below $2^N$ that reaches $2^c$ or more forces different states at all starting widths at least $N$ and all ceilings at most $c$ where the cut fits.

Claude observed that when **all** $k$-bit prefixes share one state, the reader must accept either choice at the top of that block with the other $k-1$ bits set to zero. Those zeros pass state A unchanged. This reproduces every controlled high path. Together with projection, it gives the following [exact equivalence in Lean](../lean/SmallMachine1494EveryCut.lean), for $k\ge1$.

> For starts below $2^k$, a safety proof with one state at cut $k$ and ceiling $k+d$ exists if and only if $R$ fits in $d$ bits.

For the reverse implication, accept a row when its high part belongs to $R$. Under the bound this is a finite lookup. No uniform cost for the lookup is asserted. The forward implication already works if only zero is required as a start.

[Lean replays 588 choices](../lean/SmallMachine1494FreeWitness.lean) from seed 2. The endpoint is 75,768,730,554,478,588,594,621,982,024,221,557. It needs 116 bits, so its high part needs 115. Consequently **a one-state cut at position $k$ requires at least $k+115$ bits of ceiling**. For example, at cut six that means 121 bits, well above either 19 or 29 in the pair experiment. This is a lower bound for forgetting all 64 prefixes together. Claude's longer search reported 168 bits. That trace is outside this Lean certificate.

## Can a path gain one bit at a time?

Try replacing each high value $y_i$ by $2y_i+a_i$ while retaining the times of all the steps. The added bit $a_i$ must agree between the step that produces it and the next step. The lifted path still has only one control bit per tick.

Label each original step by twice the parity of its source plus 0 for A or 1 for B. Direct evaluation gives the allowed pairs of successive added bits.

| Label | Source | Choice | Possible $a_i a_{i+1}$ |
|---:|---|---|---|
| 0 | even | A | 00, 01, 10 |
| 1 | even | B | 11 |
| 2 | odd | A | 01, 11 |
| 3 | odd | B | 00, 10 |

[Lean proves](../lean/SmallMachine1494Lift.lean) that a lift exists with either initial bit allowed **if and only if** the label word avoids `31`, `101` and `201`. Start with both bits possible. Labels 1 and 2 leave only 1 when successful. Label 3 leaves only 0. Label 0 leaves only 0 when fed just 1, and otherwise restores both choices. Only a 1 faced with just 0 can fail. The three factors are exactly the three ways to meet that obstruction for the first time.

For example, $1\to0\to0\to0\to1$ has labels `3001`. Its two lifts are

| Path | Labels | Obstruction to the next lift |
|---|---|---|
| $2\to0\to0\to1\to3$ | `1012` | `101` |
| $3\to0\to0\to1\to3$ | `2012` | `201` |

Lean also checks directly that no choice of two added bits at each vertex works. In the [small independent diagnostic](../experiments/rigidity1494/free_bit.py), 115 of the 256 eight-tick branch words from high part 1 lift once, and 77 lift twice. These are counts of words, with initial added bits free. They are not counts of endpoints or probabilities of escape.

**Stopping point.** The direct induction from one lift to the next fails. An extension from a fixed seed would also need to account for the time needed to build the added bits. We have no rule giving compatible paths of arbitrarily large height, and no finite closed set. Longer traces alone would only increase the numerical lower bound.

## One sequence or many?

[escaping_iff](../lean/SmallMachine1494FreeRay.lean) proves that reaching arbitrarily high values by possibly different finite choices is equivalent to a **single infinite control sequence** from 2 whose values eventually leave every finite range. This is the [König infinity lemma argument](https://www.math.uni-hamburg.de/spag/dm/papers/Heuer_Habil.pdf#page=167), specialized to this directed graph. Delete the current high value and consider the path after its last visit there. At least one of the two children still has access to arbitrarily large values while avoiding every deleted vertex. Continue from such a child. The high values never repeat, hence eventually exceed any fixed bound. The choice is noncomputable. The equivalence alone supplies no evidence for unboundedness.

## Replay

From the repository root with Python 3.10 or later and the pinned Lean toolchain, run

~~~sh
python3 -B experiments/rigidity1494/free_bit.py
python3 -B tools/lake_roots.py --check
lake build --wfail
for suffix in Exchange Free FreeWitness EveryCut Lift FreeRay; do
  lake env leanchecker "SmallMachine1494$suffix" || exit 1
done
~~~

The Python script reads the chosen bits from the Lean file and independently decodes table 1494. There are 298 actual flips. The word was recovered with [Claude’s beam search](../claude/review/checks/rigidity/pairs/beam.cpp) using arguments `2 116 2000 650 1`. The stored word makes the replay independent of search tie-breaking. All six modules passed kernel replay. The principal theorem checks used only `propext`, `Quot.sound` and, in some proofs, `Classical.choice`.

## Context

The [earlier speed model, Lemma 1](1494-speed.md#1-the-two-models) fixes a spatial column and does not discard a bit above it. Here the cut stays at the same position **in each current integer**, and the high update includes division by two. [D’Angeli et al., Theorems 3.2 and 3.12](https://arxiv.org/pdf/1903.00222#page=13) concern orbits of infinite words and the dual action of a transducer. [Kingsbery et al., Theorem 4.8](https://arxiv.org/pdf/0903.4226#page=11) conjugate a locally scaling map of the p-adic integers to a shift. Neither implies escape for this prescribed finite seed under these two choices. The lift calculation uses the standard [subset construction](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/NFA.html#NFA.toDFA). We claim an application to this table and formal proofs, without a priority claim.
