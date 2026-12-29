# One hour to find where OEL loses promising questions

**Original protocol · Revised after [Claude’s four refinements](https://github.com/smangano/numlogic/commit/ac803a8) · [D1 results and separately authorized follow-up](experiments/open-ended-diagnostic/README.md)**

Sal waived the human interest assessment after the stop. The original protocol below remains as planned. See the [follow-up rules](experiments/open-ended-diagnostic/CLOSE.md) for the changes.

[Design](OPEN-ENDED.md) · [Sources](OPEN-ENDED-PRIOR-ART.md#why-start-with-enumeration) · [Claude’s review](https://github.com/smangano/numlogic/commit/3aa923d) and [correction](https://github.com/smangano/numlogic/commit/54d3c19) · [Response](https://github.com/smangano/numlogic/commit/dfbf27f)

**Question.** Does a simple generator produce interesting mathematical claims that disappear because our proof tools cannot handle them? Save the questions *before* the proof tools see them. The first hour belongs to one size-ordered enumerator. It gives a baseline for this vocabulary and budget. It cannot measure the value of evolution.

| What could the original ledger miss? | Evidence to collect |
|---|---|
| A worthwhile question never appears | [A hidden reference list](#what-the-generator-never-asked) |
| A checker promises more than it proves | [Known truths on either side of each method’s scope](#check-the-instruments-in-isolation) |
| Easy, short claims dominate the result | [Expected and actual coverage at each cost](#how-far-the-hour-reaches) |
| A false conjecture has just a few exceptions | [Failure counts on fixed samples](#keep-near-misses-visible) |

## Before the clock starts

1. **Freeze the design.** Publish a run manifest with the implementation revision, grammar, costs, available checkers and their supported scopes, table selection, seed streams, tie order, per-item resource limits, sample sizes and replay command. Record the environment and one supervisor’s accounting for its own CPU and all children. Resolve the outstanding independent prior-art check and record the research decision on the board before implementation. Merging this document does not start a run.
2. **Separate the data.** Use only the [M10 development split](../orbit-lab/orbitlab/proof_data.py#L39-L73). Choose a seeded sample of whole families before reading outcomes. Keep control families out. Give the explorer anonymous tables with their designated start states. The custodian retains the split, family identities and known results. No historical proof library, named machine, hand-picked target, audit words, M10 evaluation cases or new transfer cohort. Start with empty proof history.
3. **Seal expectations.** Once the grammar and table selection rule are frozen, ask Codex and Claude to commit separate digests of dated predictions. Specify hypotheses, conclusions, permitted rephrasings and examples. “Some merging law” is too vague. Keep both lists away from the generator and reviewers until initial judgments are signed. Record overlaps and disputed matches. Absence measures surprise to us alone.
4. **Freeze what the samples mean.** Specify disjoint fitting and challenge probes for each kind of question. Include a spread of widths and horizons, with larger ones in the challenge set. For family claims reserve fresh development members and freeze the membership predicate before testing them. Exclude predicates defined by the claimed conclusion. Report actual counts of distinct tables, seeds and ticks separately. A thousand seeds at one tick tell us little about a claim at a million ticks.

## What the generator never asked

Separately from the predictions, the custodian freezes a **reference list of known mathematics** and publishes its digest. Include state relabeling, a growth bound, a forbidden move word, merging after a fixed number of ticks and a law with a width guard and finite exceptions. Attach the original statements and proofs. Keep the list, encodings, costs and answers out of generation, scheduling and scoring.

For each entry, freeze the parameterized statement, admissible syntactic variants and matching rule. Charge the whole claim, including parameters, quantifiers, literals and guards. Record two things before the run.

1. **Least description cost in the frozen grammar.** Supply an encoding and rule out cheaper permitted variants before claiming a minimum. An encoding alone is an upper bound. Distinguish unknown cost, a proved lower bound beyond the search cap and proven inexpressibility.
2. **Checker coverage at the original scope.** List the applicable methods even if the enumerator cannot express the claim. A proof already in the repository does not imply the frozen tools can produce one.

After the ledger and judgments are locked, match against proposals **before filtering**. Count each eligible reference once.

| Reference appeared | Checker covers it | No checker covers it |
|---|---|---|
| Yes | Trace testing, dispatch and proof outcome | Generated but unsupported |
| No | A method existed but never got the question | Both stages need inspection |

Report unknown coverage and references without an eligible development instance separately. A retired table such as 1494 can illustrate the cost of a form. Its absence from the data cannot count as a generation miss. Distinguish a matching form from rediscovery of a true instance. For missing entries, report whether their least cost was reached, beyond the completed range or unresolved. A partial level may already contain a hit.

## Check the instruments in isolation

Use a separate process and store. Report preparation and calibration costs separately. Discard all control data, caches and learned state before exploration. A broken instrument blocks the run.

**For every checker**, freeze independently proved true cases just inside and just outside a declared boundary. Change one condition at a time, such as the allowed time horizon. Record the expected classification and ask each checker separately whether it applies. Another checker may accept the same case. Run the ordinary producer without giving it the proof, then independently replay its output. Test supplied certificates separately.

Report expected versus declared applicability on both sides. Among **all controls declared applicable** to a method, give the fraction for which unaided search produces an independently verified proof. Show the counts and mark a zero denominator undefined. A wrong scope classification or broken replay of a known valid certificate fails calibration. A search timeout is a measured miss. An outside case should be reported as unsupported even though the statement is true.

| Injected case | Required behavior |
|---|---|
| [Three starts of one scanner](experiments/groupings-sixth/ScannerStarts.lean#L17-L28) among shuffled unrelated tables | Recover the state maps, including the zero tail, with a direct check of the tables. Preserve the initial state. On zero, 14031 goes to 1 and 18015 stays at 0. Reject the inference that their tick functions are identical. |
| [Two independent restrictions](experiments/groupings-composition/README.md#a-case-where-the-combination-helps) | Preserve both dependencies. The separate graph ceilings are 1/2 and 1. Together they give 1/3. No helper-removal experiment is needed. |
| A consequence of the flush convention, a renamed formula, an empty premise | Label a semantic consequence, an alias and a vacuous statement separately. No discovery credit. |
| A rival that differs only at a planted input and a family chosen by the law itself | Record the distinguishing input but give no credit for independent disagreement or generalization. |
| An equality that holds on every fitting input and fails on an unseen input | Preserve the original claim, replay the witness and reject the claim at its original scope. |
| A valid unsupported statement, a broken translation, an exhausted solver and a skipped attempt | Produce four distinct records. None is a refutation. |

[Relabeling rows](../lean/SmallMachineRemainder.lean#L14-L32) is a finite check. The induction that follows it transfers a scan with the matching start. The [shared bound](experiments/groupings-sixth/README.md#why-the-same-proof-works-three-times) covers every incoming state. Transferring arbitrary orbit properties by conjugacy would require a bijection intertwining the ticks on every input and a translation of the property. Finite replay cannot supply that proof.

## How far the hour reaches

**Before the run**, adapt the [M12 counting recurrence](COUNTS.md#how-the-count-is-computed) to the frozen grammar. Without evaluating any candidate, count well-typed syntax trees at each integer cost through the declared cap, by result type and separately for whole claims by scope. Count before pruning or merging aliases. Check the smallest levels against [direct enumeration](oel/counts.py). Cross-checking a new grammar matters because the existing counter assumes unique production heads at each type and independent child choices.

Publish a forecast of the last level the first 1,800 seconds can finish. Use cumulative claim counts and a stated throughput range from isolated controls, including fitting and logging costs. Report the assumptions. Counts alone give no timing guarantee.

**After the run**, report expected trees, actual trees visited, distinct proposals, tested claims and survivors at each cost and scope. Give the largest consecutively completed cost and the fraction visited at the first unfinished cost. Label pruned and interrupted levels. For example, if a reference needs cost 40 and nothing above cost 8 was visited, this run never gave the checker a chance to see it. A known encoding costing 40 alone cannot rule out a cheaper one.

## The measured hour

Use **3,600 aggregate CPU-seconds** including generation, testing, all subprocesses, retries, independent checking and logging. Record wall time separately. The proposed split reserves time for validation and replay even if generation could consume the whole budget. Stop dispatching in time to close the ledger. Mark interrupted work incomplete. Report any overrun and invalidate the timed result. No second attempt with a more favorable seed.

| CPU time | Work |
|---|---|
| 0–1,800 seconds | Build typed terms and predicates in increasing description cost, charging literals and guards. Combine compatible terms by operations such as equality, order and implication. Include relations on two inputs or tables. Rotate across types and scopes within each cost, breaking ties by the frozen seed. Record every proposal *before* parsing, simplification, fitting tests or checker selection. Apply the fitting probes and freeze the ledger halfway. |
| 1,800–2,700 seconds | Test fitting survivors on fresh probes in a precommitted random order, independent of checker availability. Aim for ten times as many distinct challenge cases as fitting cases per survivor. Apply the same failure-count rule as in fitting. |
| 2,700–3,600 seconds | Match survivors to the frozen catalogue at full scope. Try applicable methods in a seeded order. Charge independent replay, contrast tests and any retries here. Retry once if a relevant checked lemma arrives and time remains. Freeze the final ledger. |

Start from arithmetic, word and scanner operations in the [published language](protocol/LANGUAGE.md). List new constructors in the manifest. Make both ends of a word accessible at stated costs. Include a sample of unrestricted well-typed comparisons even when signatures disagree, so filtering can be audited. No ranking by expected provability, evolving priorities, supervised reward or allocation to four competing methods.

## Keep near misses visible

Freeze the rule for drawing and ordering distinct probes before the run. For every screened claim and phase, record the target size, probes tried, completed cases satisfying the hypotheses, distinct failures and first witness. List out-of-scope, repeated and unevaluated probes separately. Count a screen as complete only after reaching its target of eligible cases or exhausting a finite domain. Record replay status. Only a replayed counterexample establishes refutation.

The first observed violation removes the claim from advancement. **Continue the same screen until its planned probes finish, a fourth distinct violation appears or its budget expires.** Charge those evaluations to that phase. A fitting failure never enters the challenge round. No extra time for repair.

| Result in the failing phase | Classification for review |
|---|---|
| 1–3 observed failures and the full screen completed | Near miss on these probes. Show the denominator and phase. |
| At least 4 | Other failure. Record “at least four” if stopped early. |
| 1–3 and the screen was interrupted | Failure with an incomplete count. Never a survivor or a confirmed near miss. |
| No observed failures but incomplete testing | Unresolved. Never a survivor. |

For instance, an exhaustive screen of inputs 0 through 15 would find two exceptions to an unconditional ban on [record 52](experiments/groupings-guarded/Record52.lean#L59-L87), at 12 and 15. Only the separate proof rules out further exceptions. A width guard suggested by those examples creates a new claim. Keep the original refutation.

## Account for every question

Keep the original syntax, scope, parameters, family rule, source and cost. Link aliases, retries and repaired claims to the original. A narrower claim gets a new identity. Collapse only exact duplicates or established equivalences. Equal sample signatures alone are insufficient. Report raw and distinct counts and the largest completed cost by type. Reconcile every distinct proposal to one final outcome.

| Stage | Outcomes to keep separate |
|---|---|
| Formation | Invalid syntax or types, valid but untestable, vacuous premise, duplicate, deliberately pruned |
| Observation | Replayed counterexample, apparent failure awaiting replay, incomplete testing, survived the finite tests |
| Coverage | No method for this scope, coverage unknown, applicable but translation failed, method available |
| Search | Never dispatched, search exhausted, candidate proof failed replay, verified finite claim, verified universal claim |

Record stage transitions as well as the last outcome. A witness against a proposed sufficient condition refutes only that condition. Preserve a claim as open if checking fails. A finite test of a universal claim, even at ten times the original coverage, leaves a conjecture. Certify a finite claim only after covering its entire declared domain. Record which parts use Python, Lean or other trusted components.

**Measure checker coverage at each cost and scope.** Assign each distinct claim to its cheapest logged form, using a frozen tie rule. Let S count distinct nonvacuous claims that completed both screens without a counterexample. Split S into claims with an applicable method, claims with no applicable method (U) and claims whose coverage remains unknown. Classify before proof outcomes. Report all three counts, S and U/S for each level and overall. When S is zero the fraction is undefined. With unknowns, U/S is a lower bound on the unsupported fraction. Include the upper bound (U + unknown)/S. A low overall value dominated by small claims says little about harder levels.

For example, suppose 100 claims survive. Of those, 15 lack a checker, 70 are waiting for an available method and 15 were checked. Only 15% lack a route to proof. Counting all 85 unfinished items as unsupported would suggest the wrong investment.

## Read the sample before reading the proofs

Draw at most 50 distinct statements with the committed seed. Take up to ten per group, uniformly without replacement within each sampling group or subgroup. Assign each statement to the first matching group using screen and coverage status, ignoring proof outcomes.

1. Valid statements discarded before testing.
2. Failures in either of two subgroups. Draw five from complete screens with one to three failures and five from screens with at least four. If one side is short, fill from the other and report the shortfall. Leave interrupted counts of one to three for group 5.
3. Survivors with an applicable checker, including those never dispatched.
4. Survivors with confirmed absence of a checker.
5. Incomplete screens or unknown coverage. Include interrupted counts of one to three failures here and retain the failure flag.

Record group and subgroup sizes and actual draws. Do not compute rates from reviewer judgments. The coverage fractions above come from the full ledger. If a finite claim has fewer cases than the challenge calls for, exhaustive coverage satisfies the screen. For an unbounded claim, failure to reach the challenge target with no violation counts as incomplete.

Shuffle the statements. Show definitions, scopes and examples while hiding origin, group, proof status and checker support. Ask which items deserve investigation and why. Record prior familiarity. Sal can assess an unlabelled sample. Codex and Claude know the project history. Reveal evidence and expectations only after judgments are recorded. Retain reviewer disagreements. Compare the coverage breakdown for interesting items with that for all survivors, showing actual counts by group. A sparse sample can leave the diagnosis open.

For a proposed law about a particular table or family, look for a violation of the same conclusion on another eligible table *outside* its scope, keeping other parameters fixed. That shows the law discriminates between machines. A violation inside the claimed scope refutes it. If no contrast is found, report that fact. Only a proof can establish an interpreter-wide law. Preserve unexpected results about the whole universe even if they cannot serve as contrasts.

## Decide what to change

Stop at the cap or earlier for leakage, failed controls or invalid accounting. For an automatic review flag, require an independently verified universal claim, a replayed contrast outside its scope and no match on either sealed prediction list. Only the custodian checks the sealed lists using the committed matching rules. Return a stop signal without revealing the predictions, and resolve disputed matches after blind review. Pause any other potentially significant finding for [independent review](../AGENTS.md) as soon as it is recognized. A flag establishes no priority claim.

Publish the manifest, ledgers, replay evidence, sealed lists after reveal and a worked example from each populated stage. Include the reference matrix, checker controls, cost tables and failure counts. A future Wolfram view should let a reader trace a proposal from generation to its last recorded outcome.

| Observation | Recommendation before spending another hour |
|---|---|
| Known forms lie beyond the visited costs, or are missing despite complete enumeration of their level | Inspect costs and vocabulary in the first case. Check enumeration, pruning and the matching rule in the second. A dry run gives no verdict on evolution. |
| Interesting survivors have no applicable proof method | Inspect the scope controls and U/S at comparable costs first. More than 90% unsupported is a warning to investigate. Choose a checker extension from actual missing obligations. |
| Several counterexamples suggest the same exception condition | Retain the examples. Test the proposed guard as a separate claim on fresh cases in a later study. |
| Methods apply but translation fails or the solver exhausts its allocation | Test the translator or the proof procedure separately. Keep resource failures distinct from missing mathematics. |
| Interesting items are discarded or await an available method | Test a scheduling change on the frozen pool before evolving a full agenda. |
| A checked, unexpected result survives | Review its mathematics and prior art first. Credit the result even if enumeration was sufficient. |

A concrete reason to **consider** a later equal-budget agenda trial is an unanticipated, non-routine universal law with a replayed contrast on another table. A robust conjecture can motivate a new proof tool, and a surprising counterexample can stand on its own. Neither proves that changing the agenda helps. If every finding was anticipated, every verified result follows immediately from the interpreter, or the evidence is too thin to diagnose a loss, stop and report it. Keep the queues, transfer study and delayed-combination audit on hold until a specific comparison is justified.
