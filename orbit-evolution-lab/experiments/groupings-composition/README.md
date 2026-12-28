# Combining proofs of forbidden moves

Suppose two programs discover different restrictions on the same machine.
Each can keep its own proof. Lean takes the signed changes in bit width
that each proof rules out and asks how fast an orbit could still grow.

[Claude proposed this separation](https://github.com/smangano/numlogic/blob/1101c7d/MESSAGE_BOARD.md#L24424)
after a single refinement path on 1494 passed a million reader states.
The implementation uses **one small graph of move histories**. It never
needs a tuple of all the programs' reader states.

## A case where the combination helps

Consider a synthetic system that can gain one bit, hold its width or
lose one bit. Write these moves as G, H and L. Two independent graphs
rule out GG and GHG respectively. On a transition into a hold, the
second graph remembers whether the preceding move was a gain.

| Forbidden words | Fastest surviving repetition | Sharp graph rate in bits per tick |
| --- | --- | ---: |
| GG | GH | 1/2 |
| GHG | G | 1 |
| Both | GHH | 1/3 |

Why can a loss immediately after a gain be allowed? A loss cancels the
gain. To accumulate another bit without losing one, the machine must wait
through at least two holds. Lean checks both the upper bounds and the
matching graph cycles in [OELGroupingComposition.lean](../../../lean/OELGroupingComposition.lean).
Those cycles witness what the restrictions permit. They need not occur on a real orbit.

For the joint certificate, read a trace **backward**. Its three possible
stored beginnings are the empty word, G and HG. These are the distinct
proper endings of the excluded words, together with the empty word.
Prepending G to either G or HG would complete a forbidden word.
Prepending H to G produces HG. Prepending H to HG loses the partial match.

The price proposal gives 0, 2 and 1 respectively. For the proposed rate
1/3, prepending a move of gain $m$ must increase the stored price by at
least $3m-1$. For example, prepending G to the empty word raises the
price by 2. Each of the next two H moves lowers it by 1. Summing all
the checked inequalities gives

$$
3\bigl(w(x_t)-w(x_0)\bigr) \le t+2.
$$

The 2 matters. A single initial gain can precede both holds.
The controls reject a smaller allowance with these prices, a constant
price, a zero denominator and **every** certificate claiming rate 1/4
for this graph. As a separate nonvacuity check, both tracking assumptions
hold for the existing halving machine 7998. Its own direct proof is stronger.

## What the generic theorem requires

1. Prove `Alphabet c A` for **every** input, including zero. Signed gains
   are exact width differences. A one-sided bound cannot substitute for a move.
2. Prove `Avoids c F`. For each forbidden word in the finite list, a proof
   must rule it out starting at every input. This covers every position
   along every orbit. A restriction conditional on a minimum width or a
   particular starting state needs additional justification. It cannot be
   inserted unconditionally.
3. Combine any two such proofs with `Avoids.append`. The scanner code must
   agree. The readers, graphs and proofs may differ.
4. Choose integers $a,b$ with $b>0$. Supply a price function or try
   `propose A F a b` on small graphs. Check `Checked A F a b d p` using
   `decide +kernel`. The checker verifies every permitted transition and
   the allowance relative to the empty context. The proposal routine has
   no authority to certify its own result.

The [generic Lean module](../../../lean/OELGroupingExclusions.lean) proves
`Checked.bound` for every input and every number of ticks, including zero.

$$
b\bigl(w(x_t)-w(x_0)\bigr) \le a t + d.
$$

The graph uses at most $1+\sum_{u\in F}|u|$ states by `states_size`.
That bounds the number of contexts. It makes no guarantee about the cost
of discovering each exclusion, evaluating a Lean term or finding good prices.

### Why a cycle calculation suffices

The context of a word is its longest prefix that is a proper suffix of
a forbidden word, with the empty word always available. The lemmas
`allowed_iff` and `context_step` show that it retains all the information
needed to check a new match and update the context. This implements
[the Aho–Corasick matching invariant](https://cr.yp.to/bib/1975/aho.pdf#page=5)
in reverse. Graph edges point from the updated context to the old one,
so a real trace gives a walk ending at the empty context.

Give each edge weight $bm-a$. Every closed walk has nonpositive weight
exactly when no cycle has mean gain above $a/b$. By
[the finite graph theorem](../../../lean/OELGroupingCycles.lean), this is
equivalent to having integer prices. One can take the greatest weight
attainable from each vertex, including the empty walk. Returning to an
already visited vertex cannot help, so a graph with $n$ vertices needs
an allowance of at most $(n-1)W$, where $W$ is the largest of zero and
the scaled move weights. The proof works for disconnected graphs too.

`cycle_iff_checked` proves the equivalence at that allowance.
`bound_of_cycles` applies it to scanner orbits. A directly checked table
can give a better transient, as in the example above.
[Prior art and scope](../../../PRIOR_ART.md#evolving-groupings-on-1494)
explain which parts follow from existing methods.

## Public 1494 control

[Public1494.lean](Public1494.lean) imports the unchanged
[14-state proof](../groupings-reduction/verified/Proof001.lean). It
checks that every change is $+1$, $0$ or $-2$ and uses only the
previously public GSSGGG exclusion. Here S means losing two bits.

The six-state context graph still admits an all-gain loop. Lean proves
that **every** rate certified on this graph is at least 1, whatever the
additive allowance. The original reader graph certifies 1/4 because its
edges constrain the order of moves in additional ways. This example
shows what can be lost by exporting a single fact from a richer proof.
It gives no evidence of an all-gain orbit on 1494.

The 91 historical patterns remain sealed. No comparison, membership
query, search for additional patterns or reconstruction is part of the replay.

## Replay

From the repository root, with the pinned Lean toolchain installed, run

```sh
bash orbit-evolution-lab/experiments/groupings-composition/replay.sh
```

This builds the modules with warnings treated as errors, recompiles the
public certificate in a temporary directory, runs `leanchecker` on five
modules and reports the main axioms. The checked bounds and controls
use only `propext` and `Quot.sound`. The general existence proof also
uses `Classical.choice`. There is no external solver.
