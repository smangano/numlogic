# D2 · Can the lab invent a reusable definition?

**Design for independent review.** No D2 search has run. [D1 results](experiments/open-ended-diagnostic/README.md) · [Roadmap](ROADMAP.md)

D1 could ask whether one value was smaller than another. It could prove the comparison by tracing two machines in parallel. We had to supply the explanation afterwards. D2 asks whether the lab can invent a concept such as “these states give the same future outputs” **before anyone shows it the comparisons it will be asked to explain**.

Give the explorer anonymous transition tables and elementary operations on bits, words and states. Require it to write definitions, prove facts about them and commit a small library. Only then may a separate proof builder see the D1 questions. Evaluate which explanations the library enables. Keep other discoveries available for independent scrutiny, including ones that help none of these questions.

| Retrospective benchmark | D1 bindings | What an explanation has to account for |
|---|---:|---|
| Input and flush bounds | 303 | Why local output constraints give whole-word bounds |
| Highest pair | 32 | Why evidence near the end limits the loss of width |
| Common high part | 12 | Why agreement, once established, persists for arbitrarily long continuations |
| Strict low difference | 8 | Why a local difference suffices for a strict inequality in a known direction |

Report each separately. These public examples measure rediscovery. A proof by the D1 checker alone earns no concept credit. The central risk is that the primitives or the proof builder already contain the explanations. A no-library control, a direct search and a compression-only control must reveal how far the supplied machinery goes.

[Evaluator's exact tests and worked example](D2-BENCHMARKS.md) · [Closest precedents and strongest competitor](D2-PRIOR-ART.md) · [D1 population](experiments/open-ended-diagnostic/FREEZE.md#population)

## What the lab could invent

Take two binary words. Suppose the lab singles out the positions where their bits differ. It could ask whether every difference lies in a set of positions, whether the set changes when both words lose a digit, or whether two such constraints can be chained. That turns one observation about two machines into a possible tool for reasoning about others.

For example, imagine the lab proposes a relation $R(u,v)$ meaning that every 1 in $u$ is also a 1 in $v$. It can establish that $R$ is transitive, that deleting the low bit of both arguments preserves it and that it implies numerical order. A single table observation could then become a law about **any number of ticks** by induction if an appropriate step is proved. D2 only checks the finite-word implications and fixed compositions. An unbounded induction claim goes into the review queue unless it has its own proof.

There are four different achievements here.

| Evidence | What we will say |
|---|---|
| Generated a true constraint on scanner outputs | Found a law |
| Abstracted a nontrivial predicate and proved how it behaves on arbitrary arguments | Formed a concept |
| Used it in independent checked arguments or transferred it to a fresh case | Demonstrated reuse |
| A search with concept formation produced capabilities missing in matched controls | Evidence that this search policy helped within the budget |

The example, the four benchmark labels and all worked solutions live on the examiner's side. Supplying $R$, its laws or a test for it to the explorer would give away much of A.

## Two rooms and a frozen handoff

~~~text
      G    B    O    P
       \   |   |   /
    explorer proposes definitions, questions and repairs
             ↕
    verifier checks tables, laws and counterexamples
             ↓
    commit the library, complete log and nominations
    ─────────────── no feedback across this line ───────────────
             ↓                               D1 comparisons
    typed statements with opaque names ────────→ proof builder
                                                       ↓
                          independent replay and structural audit
~~~

**Exploration.** Supply the [scanner semantics](oel/scanner.py) and the ten public [tables](experiments/open-ended-diagnostic/tables.json) in a clean input bundle. Shuffle tables and rename states consistently, moving the distinguished start with the permutation. Give every table and ordered pair equal access. The explorer can choose a question without submitting a final comparison. Give it four views.

- **G** gives the construction constraints and legal changes of representation.
- **B** gives the transition and output relations.
- **O** lets the explorer choose inputs, intermediate states and observations.
- **P** begins empty. It records the explorer's own proof attempts, reusable subproofs, broken obligations and counterexamples. A repaired claim gets a new ID linked to the old one.

Exclude the rest of the repository, network access, machine numbers, family labels, goals, old proofs and review text. In particular exclude the D1 checker, structural tests, released predictions and all earlier failed attempts on these questions. Precommit the bundle, source, cost model, seeds, scheduler and evaluator. Use an allowlisted process for generation. Keep all public artifacts reproducible without the private D1 archive. These barriers protect the **run**. The designers already know the answers.

**Handoff.** Commit one library per policy and seed before opening any exams. Keep every rejected entry and dependency in an audit log. A separate verifier replays proofs against the tables. The builder gets only canonical typed formulas with anonymous IDs and the verified bindings on which they hold. Expand definitions for an interface audit. Permit only the declared public word and position operations and opaque wire arguments. Reject hidden scanner calls, state projections, encoded tables and per-goal dispatch. The builder gets no states, transition rows, proof objects, examples, hints, rankings, learned weights or executable callbacks. Sort and rename mechanically. Never let an explanation leak in through metadata.

**Exam.** Present only a comparison and its wiring, with a fresh solver for each goal. Never expose its method column. The solver can instantiate exported facts on matching wires and use the fixed logical operations. It cannot evaluate a scanner. Seal the resulting evidence before the separate structural audit. No repair in the same round.

For an inexpensive first strategy, start with no scanner facts. Ask for a countermodel to the current implication. Branch on the applicable frozen facts that rule out that assignment, in increasing cost, caching repeated supports. Any sufficient extension must eliminate that assignment. Exhausting the allowed supports would establish insufficiency of that particular library on those wires. Timing out would leave the question open.

## A language in which the lab can make definitions

Start with a typed relational core. Freeze the exact syntax and unit tests before implementation trials. Keep the same constructors in every full-language comparison.

| Supplied | Choices left to the program |
|---|---|
| Bits, positions, finite state sorts, words interpreted as eventually-zero bit streams, truth values | Which objects to pair, which positions or states to distinguish |
| Zero, one, equality, order and successor on positions, reading a bit at a position, a scanner's start, step and emission | Offsets by composition, selected observations, intermediate state relations and changes of coordinates |
| Negation, conjunction, variable identification, existential projection, substitution, typed tuples | Guards, disjunctions by negation, arbitrary-position versus anchored laws, composition and quantified relations |
| Naming an open expression, abstracting arguments, applying a previous definition | What to name, what to vary, which facts about it to seek and which later proposals use it |

Whole ticks are available as wires with the given semantics. Repeated ticks cost repeated composition. A definition is an acyclic typed expression with explicit free parameters. It must expand into this language. A claim that it applies to a scanner is a separate, universally checked fact. No built-in halving lemma, highest-pair detector, future-equivalence class, low-residue test or slot for a desired comparison. The examiner supplies ordinary numerical and width order for reading the goals. The explorer can define them from bit positions and their order.

A small example of the syntax would be $H(u,v,i)=(u_i=1)\land(v_i=0)$. The explorer can try projecting out $i$, negating the result, swapping arguments or substituting a shifted wire. It must choose to do so. Charge every operation including projection, each offset and every supplied argument. Track dependencies on the initial primitives. For richer proposals, record an unsupported claim and the missing inference. Adding a primitive later requires a new version and new controls.

**How to generate a signal without the answers.** Allow a population member to be a definition with a conjecture about it, a proposed composition or a small proof. Derive variants by abstracting constants, identifying or freeing variables, substituting a previous predicate, introducing a quantifier or changing which observation is held fixed. On a refutation preserve the witness and try both to repair the old claim and to distinguish cases it confused. Check the old and new domains for lost cases. An empty guard earns nothing.

Keep separate queues for short constructions, new distinctions, verified uses in other proposals and repaired obligations. Advance one candidate from each nonempty queue in rotation. Use a canonical tie break. In the evolutionary version parents supply typed subexpressions. Reserve one in ten proposals for independently sampled expressions, with a full evaluation turn before selection. Archive mathematically distinct unused helpers even when they have zero immediate reward. Distinct sample behavior can justify another look. Merging two definitions as equivalent requires a proof.

**Allow surprises outside the exam.** Each run may freeze three additional nominations with a transcript, strongest simpler explanation tried, scope, evidence, reason for interest and a proposed falsification or fresh use. At least one slot is available for a helper with no solved goal. Leave a slot empty if needed. Keep the full searchable log. Report verified results, conjectures and missing proof techniques separately. Nominations cannot change the D1 scores or rescue a failed comparison. Pause for the [research review](../AGENTS.md) before pursuing an unexpected result.

## What makes an explanation checkable?

1. **Prove the law.** A scanner-aware verifier checks the formula on every natural input. Compile regular relations to synchronized finite automata. Treat a quantified position as a track with one marker, allow enough zero padding for all witnesses and normalize padding after projection. Use a fixed tick delay and test the silent tail, including on the empty word. Return a real counterexample, or a replayable certificate covering initial states, all successors and accepting or terminal cases. Private state predicates stay in that certificate. Export only laws on visible wires.
2. **Prove the consequence independently.** Forget the tables. Interpret each distinct wire as an arbitrary eventually-zero stream, sharing only the explicitly identical wires. For a proposed support $L$, guard $G$ and target $Q$, check that $G\land L$ has a witness and $G\land L\land\neg Q$ has none. A failure here is a model of the premises, which may be impossible on the real machine. Never report it as a refuted scanner theorem. Recheck a successful support against the original bindings. A timeout, unsupported formula or malformed certificate stays distinct from a counterexample.
3. **Identify what was used.** Remove scanner premises one at a time, rechecking entailment until each surviving premise has a deletion witness. This is local necessity within one argument. For library-wide utility, remove all facts depending on the candidate, including proven equivalent aliases, and rerun the same solver with the same budget. Record alternate proofs and losses. Keep a second run with definitions inlined and all laws retained. Inlining must preserve mathematical implication. It can change the work needed to find a proof. A universally valid rule on arbitrary words cannot be made false by deleting it from the library. Trace the explorer's explicit use of such a rule in a derivation or in constructing an exported fact. Assess logical necessity only for the scanner information it helps supply.
4. **Test the mathematical role of the definition.** For concept credit the explorer must have submitted a nonconstant parameterized definition before the exam, a checked nonvacuous rule about its behavior independent of specific table identities, and a checked application to scanner data. Exclude identities after expansion, mere renamings of primitives or goals, and whole transition diagrams in disguise. If the exported facts determine an entire scanner on their own, flag that separately. Check for two distinct permitted outputs on the same input. Report whether removing such complete descriptions changes the results. Demand a positive and negative instance of the definition on its declared domain. For reuse require two essential uses with distinct underlying bindings or proof obligations after removing guard changes, swapping spellings and taking widths. Report uses confined to one machine family. Whether the search or the built-in verifier supplied a state relation is an explicit field.

Every definition is eliminable in principle. D2 tests whether the lab can *find and use* one. A recovered mechanism can come from ordinary law mining. Give the mining method credit even if no candidate passes the stricter concept test.

## The cheapest way to find out

**Status — hold implementation for independent review.** The numbers below are proposed pilot limits, chosen for a small, auditable exercise. They are neither D1 results nor tuned optima. Review them before the first timed run.

### Gate 0 · Can we distinguish a tool from a supplied solution?

After review, start with the examiner alone. Encode the four arguments by hand using only the proposed core, in a separate control bundle. Check the 19 A, 3 B, 2 C and 8 D reference instances, plus the 355 downstream bindings. Count start-of-word facts in full. The hand control must recover all four and explain all 355 bindings unassisted within the proposed library allowance. Require at least one passing [replacement test](D2-BENCHMARKS.md#replacement-test-for-the-third-column) per family. For example, on table 3 two zero input bits at the start force a retained one. Such boundary laws must travel through the same interface. Never use the hand library to seed the inventor.

An empty library, an alias for a comparison and a raw transition dump must all fail the concept test. Swap a binding on which a law is false, corrupt a successor, remove a necessary premise, test the zero input and vary the amount of padding. Verify rejection or a replayable countermodel as appropriate. Rename states and table order to check invariance of proof validity. If a proof of a goal needing a scanner premise passes on unrestricted wires, stop and fix the examiner. Do not lower the bar after seeing search results.

### Gate 1 · Can simple mining already do everything?

First compare an empty library, a direct local miner and compression of that miner's pre-exam output. Keep D1's original scanner-aware proofs as a reference for raw solvability only. The [attribute-exploration argument](D2-PRIOR-ART.md#could-standard-methods-already-do-it) makes this a serious test.

- Give the miner arbitrary single and paired traces, start and sliding positions, both bit values, equality and disagreement, fixed cascades and relative offsets generated in increasing cost. Enumerate short forbidden conjunctions and implications. Verify on all words. Delete redundant literals. Select shortest distinct laws first, breaking ties by number of verified bindings, then canonical order.
- Let the compression control name repeated subexpressions and fold facts in that same verified corpus by net size saved. Charge its mining time too. It cannot add consequences by querying the D1 goals. Keep the unfactored corpus for a size comparison.
- Also record what follows from the entire unrestricted mined corpus. Flag truncation. If this large corpus succeeds and the small one fails, the immediate question is how to select good laws.

**Proposed allowance.** Per library, at most 32 named predicates, 128 binding-specific fact instances and 4,096 syntax units in the exported package. Count one unit per typed syntax node, parameter, constant, reference, binding symbol and argument occurrence, with natural constants in unary. Count a shared body once, every application and each instantiation. A schema covering ten bindings costs ten binding slots even if sent in one record. Also report total fully expanded size, proof bytes after sharing identical subproofs, replay work and elapsed CPU. Limit each downstream or structural argument to eight instantiated laws, charging every repeated use on a new wire and each instantiated generic rule. The full-corpus diagnostic relaxes only the package limits. Apply this allowance to hand, direct, compressed and invented libraries. Retain the whole internal archive without allowing retrieval from it after freeze.

Use a single core and a 1,200 CPU-second diagnostic ceiling after the controls. Give direct selection and factoring 300 seconds each including mining, with a common precommitted mining prefix of at most 240 seconds. Check the ordered proposal IDs and verified corpus hashes for equality before comparing selectors. Reserve 600 seconds for replay, empty and full-corpus controls, scoring and deletions. Use deterministic allocation by goal ID within each comparison and log exhaustion. Stop at the ceiling. A missing mandatory control or incomplete evaluation means inconclusive. Track timeouts on replay, deletion and converse tests individually. An unfinished converse leaves equivalence open even if the forward result is established. The numbers can change before registration with reasons recorded.

**Decision.** If direct or factored mining achieves complete structural recovery and unassisted downstream coverage on all four, retire D1 as a way to distinguish search methods. Report the useful explanation and any missing concept evidence. Move to a harder, independently chosen test only after review. If even the hand control fails, resolve expressibility or accounting first. If the direct methods leave a specific gap, state exactly which premise, combination or selection they missed. A gap caused by an unfinished verifier is an engineering task.

### Gate 2 · Did inventing and retaining concepts help?

Only after a meaningful gap survives, freeze **a new comparison**. Keep the gate 1 results out of the generator. Use the same tables, anonymization, library limits and proof builder. Compare size-ordered enumeration of the full grammar, independent random typed proposals and the evolving archive. Include a version of the latter with cross-proposal definition reuse disabled but full expansion permitted. Keep the direct and compression baselines. Give each the same CPU, replay and proposal allowances and paired seeds, registered before running. Any development after seeing gate 1 makes this a retrospective comparison. No tuning on an exam followed by calling the same exam blind.

Publish the four separate rows even if one method wins on 303 easy bindings. Record each definition's origin, cost, uses, lost and gained proofs by ID and the result of deletion. A policy merits a **fresh test** if it supplies a checked reusable concept enabling a mechanism or independent uses missed by the simpler controls. Identify the competing explanations and any regressions. Require a separate replication before claiming a policy advantage. Stop this line on D1 if differences reduce to aliases, timing alone, or selecting more guard variants. A surprising independent nomination gets its own review regardless of this decision.

### After D1

A future custodian should choose unrelated scanner families after the protocol is fixed and before seeing libraries. Freeze definitions and generic rules. Allow only mechanical testing of their hypotheses on the new tables, with fresh binding certificates. Withhold all downstream questions until that step ends. Publish every attempted case and absence of applicable hypotheses. Renaming states or changing the start of an existing family is a robustness check. New families are needed for transfer evidence. Leave the M10 reserve and M16 untouched.

[Claude's suggestions](https://github.com/smangano/numlogic/commit/7c9df32) remain useful separate tests. Expanding the D1 checker changes coverage on the 204,004 unsupported survivors. A bounded choice of a time to descend or repeat changes the questions. Neither intervention measures whether OEL can invent a concept. In particular, a fixed time bound is a finite disjunction, and a scanner can carry information from low to high bits even within one tick.

**Planned Wolfram inspection.** Export a manifest, typed definitions, checked bindings, proof dependencies, countermodels, timing and the per-ID results as versioned data. A read-only notebook should let Sal choose a definition, expand it, trace a witness, inspect the earlier failed attempt, and compare the original proof with removal and inlining. Keep a separate page for unused discoveries. The notebook consumes frozen results and cannot change scores. This proposal adds no runtime or notebook dependency.
