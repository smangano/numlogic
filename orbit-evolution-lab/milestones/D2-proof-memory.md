# D2.3 · When does a proof help another proof?

[Claude’s proposal after PR #140](https://github.com/smangano/numlogic/commit/ec9dfea) · [Previous experiment](D2-counterexamples.md) · [Original plan](../examples/d2/counterexample-plan.json)

**Remembering proved statements helped. Remembering open questions helped just as much.** The lab proved 6, 9 and 12 of the same 36 claims under the three policies. In a separate test it generated the six missing proofs with no history at all. Simply trying the available stronger comparisons did just as well as using information from a failed induction.

[Open the Wolfram notebook](../wolfram/D2ProofMemory.nb) · [Three-policy results](../examples/d2/proof-memory.json) · [Isolated goals](../examples/d2/strengthening.json) · [Generated Lean for #7](../examples/d2/Strengthen07.lean)

## Which proofs came from memory?

| Policy | Direct proofs | Derived proofs | All proved | Refuted | Open |
|---|---:|---:|---:|---:|---:|
| No memory | 6 | 0 | 6 | 24 | 6 |
| Earlier proofs | 6 | 3 | 9 | 24 | 3 |
| Earlier proofs and a queue | 6 | 6 | 12 | 24 | 0 |

Each goal asks whether two registers satisfy a comparison after **every finite bit string**, including the empty string. The direct rule tries to prove that the requested relation itself holds initially and survives each bit. If that fails, it looks for a word that refutes the claim. Six weak inequalities passed neither test.

| Weak goal | Strict proof | First step both are available | How it closed |
|---|---|---:|---|
| #7 | #12 | 12 | Waited 5 proposals |
| #10 | #15 | 15 | Waited 5 |
| #13 | #8 | 13 | Immediately |
| #16 | #35 | 35 | Waited 19 |
| #21 | #18 | 21 | Immediately |
| #31 | #4 | 31 | Immediately |

In the notebook choose **Evaluation → Evaluate Notebook**, then **Queue**. Choose **At arrival** for #7 and advance to #12. The queue policy can now close #7. At #13 both policies with memory can use #8 immediately. Reordering the proposals could change the middle score. The queue removes that particular dependence on order because each derived goal needs just one direct proof.

## How #7 works without a stored theorem

Start at $(L,R)=(0,3)$. On a zero, move to $(2L+1,2R)$. On a one, move to $(2L,2R+1)$. [Goal #7](../examples/d2/weak-07.json) asks whether $L\le R$ always holds.

1. **Find where induction breaks.** The state $(0,0)$ satisfies $L\le R$, but a zero sends it to $(1,0)$. This disproves preservation of the relation on arbitrary states. It gives no word reaching $(0,0)$ from $(0,3)$.
2. **Generate stronger comparisons.** The lab enumerates the relations in its grammar whose truth sets are proper subsets of $L\le R$. Equality admits the offending state, so the guided filter rejects it. Strict inequality excludes it.
3. **Prove the stronger statement.** The gap $g=R-L$ starts at 3. The next gap is $2g-1$ or $2g+1$. Both remain positive when $g\ge1$. Thus $L<R$ holds on every word. In particular $(0,0)$ is unreachable.
4. **Recover the requested goal.** Lean checks the strict induction and derives $L\le R$. It also checks the concrete failed step and exclusion of its starting state separately. The induction proof stands on its own.

Try **Strengthening** in the notebook. Switch the gap from 0 to 1. Contrast #7 with #2, where the actual input `000` refutes the inequality.

## Did the failed step help find a stronger hypothesis?

The second test constructed only the 12 weak comparisons. The solver receives one typed goal at a time, without a proposal number, stream or earlier proof. It sees no strict partner. Six genuine input words refuted #2, #11, #20, #22, #24 and #27 before any repair. Both searches proved #7, #10, #13, #16, #21 and #31.

| Search | Alternatives considered | Stronger induction attempts | Requested goals proved | Refuted |
|---|---:|---:|---:|---:|
| Exclude the failed state, then check the start | 12 | 6 | 6 | 6 |
| Check the start alone, then try induction | 12 | 6 | 6 | 6 |

**The starting values already determine the only viable relation.** For any start satisfying $L\le R$, exactly one of $L=R$ and $L<R$ holds. Equal starting values select equality. All twelve starts in this experiment are unequal. A correct inductive strengthening must also exclude every state that can leave $L\le R$ in one step. The extra filter could rule out a doomed attempt earlier, but it saved none here. A separate regression with two equal seeds and sign-reversing updates checks that the solver can select equality.

The earlier [response rule](../oel/d2response.py) could already try relation changes. This experiment connects a concrete failed step to a generated hypothesis and checks the implication back to the original target. The result establishes the value of scheduling for the fixed direct rule. It provides no evidence that stored proofs are essential once the prover can change the hypothesis, or that the failure-guided search discovers more mathematics than enumeration. We stopped after these two tests. [D2.4](D24-evolution.md) subsequently expanded the hypothesis language.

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

The [journal checker](../oel/d2audit.py) verifies the exact earlier premise. Lean rechecks the induction proof and its consequence under `Int.le_of_lt` together. The journal also accepts an equality proof for the same folds. The chronological policies specifically test strict premises. The existing [memory viewer](../wolfram/D2Memory.nb) can trace these dependencies in an export.

## Reproduce automatic strengthening

~~~sh
python3 -B -S d2.py strengthen examples/d2/counterexample-plan.json \
  --check examples/d2/strengthening.json --replay
python3 -B -S d2.py strengthen-claim examples/d2/weak-07.json
python3 -B -S d2.py strengthen-claim examples/d2/weak-07.json --lean
~~~

Omit `--check` and `--replay` together on the first command to generate a fresh report. The check regenerates the search trace. Replay also verifies each method's claimed results in Lean. The [solver](../oel/d2strengthen.py) operates on weak inequalities of two D2.2 integer folds. Unsupported programs or unsuccessful repairs stay open. It never treats failure to prove an alternative as a refutation of the requested goal.

To inspect the three events in the original memory viewer, write a new journal after selection. The saved response cites the failed attempt. The only mathematical premise of the derived conclusion is the newly proved comparison. The standalone Lean source also includes the local obstruction.

~~~sh
work=$(mktemp -d)
python3 -B -S d2.py strengthen-claim examples/d2/weak-07.json --journal "$work/goal.sqlite"
python3 -B -S d2.py memory export "$work/goal.sqlite" --replay > "$work/goal.json"
~~~

**How the failed state is found.** For one digit write the two affine updates as $au+b$ and $cv+d$. Their difference is $(a-c)u-c(v-u)+b-d$. We seek $u\le v$ with positive difference. If $b>d$, use $(0,0)$. Otherwise put $m=d-b+1$. For unequal slopes take $u=v=m$ or $u=v=-m$, choosing the sign of $a-c$. For equal negative slopes take $(0,m)$. With equal nonnegative slopes and $b\le d$, the difference is never positive. Apply this test to both digits until one fails. For successful guided repairs Lean evaluates the original updates at that state. Python remains responsible for the translation, the search order and the counts.
