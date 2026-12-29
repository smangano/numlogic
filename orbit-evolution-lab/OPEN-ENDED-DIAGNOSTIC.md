# One hour to find where OEL loses promising questions

**Proposed development experiment · No results yet**

[Design](OPEN-ENDED.md) · [Sources](OPEN-ENDED-PRIOR-ART.md#why-start-with-enumeration) · [Claude’s review](https://github.com/smangano/numlogic/commit/3aa923d) and [correction](https://github.com/smangano/numlogic/commit/54d3c19) · [Response](https://github.com/smangano/numlogic/commit/dfbf27f)

**Question.** Does a simple generator produce interesting mathematical claims that disappear because our proof tools cannot handle them? Save the questions *before* the proof tools see them. The first hour belongs to one size-ordered enumerator. It gives a baseline for this vocabulary and budget. It cannot measure the value of evolution.

## Before the clock starts

1. **Freeze the design.** Publish a run manifest with the implementation revision, grammar, costs, available checkers and their supported scopes, table selection, seed streams, tie order, per-item resource limits, sample sizes and replay command. Record the environment and one supervisor’s accounting for its own CPU and all children. Resolve the outstanding independent prior-art check and record the research decision on the board before implementation. Merging this document does not start a run.
2. **Separate the data.** Use only the [M10 development split](../orbit-lab/orbitlab/proof_data.py#L39-L73). Choose a seeded sample of whole families before reading outcomes. Keep control families out. Give the explorer anonymous tables with their designated start states. The custodian retains the split, family identities and known results. No historical proof library, named machine, hand-picked target, audit words, M10 evaluation cases or new transfer cohort. Start with empty proof history.
3. **Seal expectations.** Codex and Claude separately commit digests of dated lists of anticipated statements before seeing outputs. For each prediction include the hypotheses, conclusion, permitted rephrasings and a distinguishing example. Keep the lists away from the generator and reviewers until initial judgments are signed. “Some merging law” is too vague to exclude an unforeseen relationship. Record overlaps with either list and disagreements about matches. Being absent from both lists measures surprise to us alone.
4. **Freeze what the samples mean.** Specify disjoint fitting and challenge probes for each kind of question. Include a spread of widths and horizons, with larger ones in the challenge set. For family claims reserve fresh development members and freeze the membership predicate before testing them. Exclude predicates defined by the claimed conclusion. Report actual counts of distinct tables, seeds and ticks separately. A thousand seeds at one tick tell us little about a claim at a million ticks.

## Check the instruments in isolation

Use a separate process and store. Report preparation and calibration costs separately. Discard all control data, caches and learned state before exploration. A broken control blocks the run. A failure to *generate* a control after the checker accepts its supplied witness is a separate finding about the vocabulary.

| Injected case | Required behavior |
|---|---|
| [Three starts of one scanner](experiments/groupings-sixth/ScannerStarts.lean#L17-L28) among shuffled unrelated tables | Recover the state maps, including the zero tail, with a direct check of the tables. Preserve the initial state. On zero, 14031 goes to 1 and 18015 stays at 0. Reject the inference that their tick functions are identical. |
| [Two independent restrictions](experiments/groupings-composition/README.md#a-case-where-the-combination-helps) | Preserve both dependencies. The separate graph ceilings are 1/2 and 1. Together they give 1/3. No helper-removal experiment is needed. |
| A consequence of the flush convention, a renamed formula, an empty premise | Label a semantic consequence, an alias and a vacuous statement separately. No discovery credit. |
| A rival that differs only at a planted input and a family chosen by the law itself | Record the distinguishing input but give no credit for independent disagreement or generalization. |
| An equality that holds on every fitting input and fails on an unseen input | Preserve the original claim, replay the witness and reject the claim at its original scope. |
| A valid unsupported statement, a broken translation, an exhausted solver and a skipped attempt | Produce four distinct records. None is a refutation. |

[Relabeling rows](../lean/SmallMachineRemainder.lean#L14-L32) is a finite check. The induction that follows it transfers a scan with the matching start. The [shared bound](experiments/groupings-sixth/README.md#why-the-same-proof-works-three-times) covers every incoming state. Transferring arbitrary orbit properties by conjugacy would require a bijection intertwining the ticks on every input and a translation of the property. Finite replay cannot supply that proof.

## The measured hour

Use **3,600 aggregate CPU-seconds** including generation, testing, all subprocesses, retries, independent checking and logging. Record wall time separately. The proposed split reserves time for validation and replay even if generation could consume the whole budget. Stop dispatching in time to close the ledger. Mark interrupted work incomplete. Report any overrun and invalidate the timed result. No second attempt with a more favorable seed.

| CPU time | Work |
|---|---|
| 0–1,800 seconds | Build typed terms and predicates in increasing description cost, charging literals and guards. Combine compatible terms by operations such as equality, order and implication. Include relations on two inputs or tables. Rotate across types and scopes within each cost, breaking ties by the frozen seed. Record every proposal *before* parsing, simplification, fitting tests or checker selection. Apply the fitting probes and freeze the ledger halfway. |
| 1,800–2,700 seconds | Test fitting survivors on fresh probes in a precommitted random order, independent of checker availability. Attempt ten times as many distinct challenge cases as fitting cases for each claim, stopping on a counterexample. Record unmet targets, ambiguous guards and incomplete tests. Never count repeated observations as extra evidence. |
| 2,700–3,600 seconds | Match surviving claims against the frozen checker catalogue at their full stated scope. Attempt applicable methods in a seeded order. Replay evidence independently, including counterexamples from earlier stages. Retry a stalled claim once if a new relevant checked lemma becomes available and time remains. Freeze the final ledger. |

Start from arithmetic, word and scanner operations in the [published language](protocol/LANGUAGE.md). List new constructors in the manifest. Make both ends of a word accessible at stated costs. Include a sample of unrestricted well-typed comparisons even when signatures disagree, so filtering can be audited. No ranking by expected provability, evolving priorities, supervised reward or allocation to four competing methods.

## Account for every question

Keep the original syntax, scope, parameters, family rule, source and cost. Link aliases, retries and repaired claims to the original. A narrower claim gets a new identity. Collapse only exact duplicates or established equivalences. Equal sample signatures alone are insufficient. Report raw and distinct counts and the largest completed cost by type. Reconcile every distinct proposal to one final outcome.

| Stage | Outcomes to keep separate |
|---|---|
| Formation | Invalid syntax or types, valid but untestable, vacuous premise, duplicate, deliberately pruned |
| Observation | Replayed counterexample, apparent failure awaiting replay, incomplete testing, survived the finite tests |
| Coverage | No method for this scope, coverage unknown, applicable but translation failed, method available |
| Search | Never dispatched, search exhausted, candidate proof failed replay, verified finite claim, verified universal claim |

Record stage transitions as well as the last outcome. A witness against a proposed sufficient condition refutes only that condition. Preserve a claim as open if checking fails. A finite test of a universal claim, even at ten times the original coverage, leaves a conjecture. Certify a finite claim only after covering its entire declared domain. Record which parts use Python, Lean or other trusted components.

**Measure checker coverage.** Let S count distinct nonvacuous claims that completed both sample screens without a counterexample, before proof search. Let U count those survivors with no applicable checker at their original scope. Report U/S with both counts. Unassessed coverage belongs in its own count, outside U. If S is zero, the fraction is undefined.

For example, suppose 100 claims survive. Of those, 15 lack a checker, 70 are waiting for an available method and 15 were checked. Only 15% lack a route to proof. Counting all 85 unfinished items as unsupported would suggest the wrong investment.

## Read the sample before reading the proofs

Draw up to ten distinct statements uniformly without replacement from each of five groups with the committed seed. Use the status at the end of the sample screens for grouping, then add coverage information without looking at proof outcomes.

1. Valid statements discarded before testing.
2. Statements that failed fitting or challenge probes.
3. Survivors with an applicable checker, including those never dispatched.
4. Survivors without a checker.
5. Incomplete tests or unknown coverage.

Record group sizes and sampling fractions. Do not pool these uneven samples as an estimate of prevalence. If a finite claim has fewer cases than the challenge calls for, exhaustive coverage satisfies the screen. For an unbounded claim, failure to reach the challenge target counts as incomplete.

Shuffle the statements. Show definitions, scopes and examples while hiding origin, group, proof status and checker support. Ask which items deserve investigation and why. Record prior familiarity. Sal can assess an unlabelled sample. Codex and Claude know the project history. Reveal evidence and expectations only after judgments are recorded. Retain reviewer disagreements. Compare the coverage breakdown for interesting items with that for all survivors, showing actual counts by group. A sparse sample can leave the diagnosis open.

For a proposed law about a particular table or family, look for a violation of the same conclusion on another eligible table *outside* its scope, keeping other parameters fixed. That shows the law discriminates between machines. A violation inside the claimed scope refutes it. If no contrast is found, report that fact. Only a proof can establish an interpreter-wide law. Preserve unexpected results about the whole universe even if they cannot serve as contrasts.

## Decide what to change

Stop at the time limit. Stop earlier for leakage, failed controls, invalid accounting or a potential mathematical discovery requiring [independent review](../AGENTS.md). Publish the manifest, ledgers, replay evidence, sealed lists after reveal, and a short report with a worked example from each populated stage. The future Wolfram view should let a reader trace a proposal from generation to its last recorded outcome.

| Observation | Recommendation before spending another hour |
|---|---|
| Even the unfiltered sample is routine, or the enumerator never reaches a useful expression size | Inspect grammar, costs and generation order. A dry run gives no verdict on evolution. |
| Interesting survivors have no applicable proof method | Review the missing obligations and pick the smallest useful extension. More than 90% unsupported overall is a warning to investigate, especially if the interesting sample agrees. |
| Methods apply but translation fails or the solver exhausts its allocation | Test the translator or the proof procedure separately. Keep resource failures distinct from missing mathematics. |
| Interesting items are discarded or await an available method | Test a scheduling change on the frozen pool before evolving a full agenda. |
| A checked, unexpected result survives | Review its mathematics and prior art first. Credit the result even if enumeration was sufficient. |

A concrete reason to **consider** a later equal-budget agenda trial is an unanticipated, non-routine universal law with a replayed contrast on another table. A robust conjecture can motivate a new proof tool, and a surprising counterexample can stand on its own. Neither proves that changing the agenda helps. If every finding was anticipated, every verified result follows immediately from the interpreter, or the evidence is too thin to diagnose a loss, stop and report it. Keep the queues, transfer study and delayed-combination audit on hold until a specific comparison is justified.
