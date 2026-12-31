# D2.17 · Can the proposer supply the missing lemmas?

**Scope and decision.** Proceed with offline verification on familiar tasks. [Claude’s review](https://github.com/smangano/numlogic/commit/c3366065) measured 5,001 kernel nodes for the body of the short clock proof, already over the old 2,048-node input budget. This describes a specific elaboration. It gives no lower bound on all proofs. The review also exhausted the named reader plans and found two ways for a bad submission to interrupt a run. Sal prioritized the proof language. No spending, model trials, reserve access or discovery scoring.

## Baseline and gap

[Draft, Sketch, and Prove, §3 and Fig. 2](https://arxiv.org/pdf/2210.12283#page=4) uses formal intermediate statements and delegates missing reasoning to an Isabelle prover. [Solar-Lezama, pp. 4–5](https://people.csail.mit.edu/asolar/papers/Solar-Lezama09.pdf#page=4) describes integer holes in partial programs. [Lean’s tactic reference](https://lean-lang.org/doc/reference/4.29.0/Tactic-Proofs/Tactic-Reference/) supplies induction, rewriting and arithmetic reasoning. These techniques already exist.

D2.15 [built the clock proof into Python](../oel/d215clock.py). D2.16 [checks a single explicit kernel term](../oel/d216gate.py). Can the same small compiler check a clock derivation and a scanner argument with the definitions, intermediate propositions and reasoning supplied as data? The host owns the final type and available library. Retain a closed expression grammar and a fixed vocabulary of proof operations. The proposal cannot import the solved theorems, run arbitrary Lean tactics or change the task. [Lean’s validation guidance](https://lean-lang.org/doc/reference/4.29.0/ValidatingProofs/) explains why arbitrary source would need a different design.

## Stop after public controls

1. Reproduce the [D2.15 clock statement](../lean/D215Direct.lean) with no supplied phase or cancellation lemma. Apply the same language to a public scanner. Require kernel replay, the axiom audit and an exact host goal. No raw code evaluated.
2. Break intermediate reasoning, remove a dependency and change a target. Return diagnostics that identify the failed step. Distinguish candidate resource limits from infrastructure failures.
3. Exercise bounded completion of a partial reader on 315, identifying the parts taken from the published solution. A solver fit still requires independent Lean verification.
4. Examine window and lock dependencies. A local pattern or an import of a table-specific solution cannot by itself earn a proof. Only count an end-to-end replay at the host goal.

Stop if any shortcut earns credit. A successful test establishes expressibility and verification only. A prospective inventor must still choose the definitions and lemmas without being given these examples.
