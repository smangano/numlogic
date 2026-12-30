# D2.3 · When does a proof help another proof?

[Claude’s proposal after PR #140](https://github.com/smangano/numlogic/commit/ec9dfea) · [Previous experiment](D2-counterexamples.md) · [Original plan](../examples/d2/counterexample-plan.json)

## Protocol before the run

**First test.** Repeat the exact 36 proposals in their frozen order. Start each policy with an empty journal. Every proposal gets its own direct attempt under the D2.2 rule. Compare the set of proved targets, counting each once. A later result cannot change what the policy knew at an earlier step.

1. **Direct** sees only the current proposal.
2. **Lookup** can cite a previously proved strict comparison on exactly the same two folds and seeds to establish a weak comparison. Only direct proofs qualify. Lean must check the weakening.
3. **Revisit** also keeps unresolved comparisons. A new strict proof triggers a retry of matching obligations immediately. Record the original goal, source and step of closure separately.

The expected proof totals are **6, 9 and 12**. This is a test of scheduling and checked proof dependencies. Stop on any discrepancy or unverified derivation. No tuning or timing comparison.

**Second test, conditional on the first.** Present each of the 12 weak inequalities separately, with an empty history and no strict partner. Keep all six false ones. A refuting input ends the attempt. On a failed inductive step, seek a concrete pair of register values and a digit that violate preservation. Search for a stronger relation in the existing grammar (=, ≤, <) on the same folds. Require that it excludes the offending state, holds initially and is preserved for both digits. Check the new proof and derivation of the requested conclusion in Lean. Count only requested goals. Compare against the same search without the offending state. Stop after this fixed set even if there is no advantage. The starting values alone may already force the choice.

## Scope and precedents

This is a requested application of known methods. [HipSpec, §2, Candidates](https://easychair.org/publications/paper/Kb7/download#page=4) retries earlier problems after a relevant lemma succeeds. Here a literal match on the two folds suffices to identify one consequence. [Bradley, *Understanding IC3*, §1.2 p. 3](https://theory.stanford.edu/~arbrad/papers/Understanding_IC3.pdf#page=3) describes using a state that violates preservation to constrain the search for a stronger invariant. Our grammar is much smaller than that family of linear inequalities. [Llano, Ireland and Pease, §4.1](https://arxiv.org/pdf/1106.4090#page=9) also guide concept selection from failed proof obligations. The question here is whether these mechanisms work in the lab and whether the failure itself contributes. Neither test measures discovery on unseen machines.

## Inspect and reproduce the comparison

From `orbit-evolution-lab/` run the independent check on the [saved comparison](../examples/d2/proof-memory.json).

~~~sh
plan=examples/d2/counterexample-plan.json
python3 -B -S d2.py proof-memory "$plan" --check examples/d2/proof-memory.json --replay
~~~

The [driver](../oel/d2proofmemory.py) runs the policies in separate fresh journals. A goal's **proposal number** is its position in the fixed stream. Its **event number** is its position in a journal, which also contains derived proofs. The policy indexes exact target programs. A strict proof adds a key for its weak consequence. A pending goal with the same key can then cite the strict event. Each derivation is a new event, leaving the original open attempt intact.

The audit separately reconstructs the expected links by looking up the strict counterpart of each open goal and comparing arrival positions. It checks every recorded source, step of closure, verdict and witness. The optional `--replay` rebuilds proof source from typed input and asks Lean to check distinct direct verdicts and derived claims. Without it, verification checks bookkeeping only. A failed checker stops the run.

To keep the raw SQLite journals and inspect individual proofs, use a fresh directory.

~~~sh
work=$(mktemp -d)
python3 -B -S d2.py proof-memory "$plan" --journals "$work" > "$work/run.json"
python3 -B -S d2.py memory list "$work/revisit.sqlite" --status proved
python3 -B -S d2.py memory export "$work/revisit.sqlite" > "$work/revisit.json"
python3 -B -S d2.py memory verify "$work/revisit.json" --replay
~~~

To apply the new rule manually in a separate copy of the direct journal, use

~~~sh
cp "$work/direct.sqlite" "$work/try.sqlite"
python3 -B -S d2.py memory weaken "$work/try.sqlite" 4 --title "Weaken event 4" --origin manual
~~~

The [journal checker](../oel/d2audit.py) verifies the exact earlier premise. Lean rechecks the induction proof and its consequence under `Int.le_of_lt` together. The existing [memory viewer](../wolfram/D2Memory.nb) can trace these dependencies in an export.
