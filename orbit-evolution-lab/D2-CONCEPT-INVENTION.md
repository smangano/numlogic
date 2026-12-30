# D2 · Can the lab invent a reusable definition?

**Implementation update.** [D2.1](milestones/D2-language.md) and [D2.2](milestones/D2-proof.md) build on the induction proposal below. The initial implementation checks two kinds of statements. The wider discovery experiment and the two-room evaluation remain proposals.

**Design after [Claude's critique](https://github.com/smangano/numlogic/commit/62f443c).** Keep the four D1 explanations as rediscovery controls. Skip the timed contest on D1. The [window check](D2-BENCHMARKS.md#what-the-window-check-settles) already shows how to recover every reference mechanism with elementary tools. The [D2.4 calibration](milestones/D24-evolution.md) later tested directed proof search on separate word examples. The blind concept experiment remains open.

[D1 results](experiments/open-ended-diagnostic/README.md) · [Roadmap](ROADMAP.md) · [Decision and next test](#decision-after-independent-criticism)

D1 could ask whether one value was smaller than another. It could prove the comparison by tracing two machines in parallel. We had to supply the explanation afterwards. D2 asks whether the lab can invent a concept such as “these states give the same future outputs” **before anyone shows it the comparisons it will be asked to explain**.

Give the explorer anonymous transition tables and elementary operations on bits, words and states. Require it to write definitions, prove facts about them and commit a small library. Only then may a separate proof builder see the D1 questions. Evaluate which explanations the library enables. Keep other discoveries available for independent scrutiny, including ones that help none of these questions.

| Retrospective benchmark | D1 bindings | What an explanation has to account for |
|---|---:|---|
| Input and flush bounds | 303 | Why local output constraints give whole-word bounds |
| Highest pair | 32 | Why evidence near the end limits the loss of width |
| Common high part | 12 | Why agreement, once established, persists for arbitrarily long continuations |
| Strict low difference | 8 | Why a local difference suffices for a strict inequality in a known direction |

Report each separately. These public examples measure rediscovery. A proof by the D1 checker alone earns no concept credit. Neither does recovering these facts from the complete lists of possible local patterns. A more informative test would ask for a predicate that makes a proposed induction go through.

[Evaluator's exact tests and worked example](D2-BENCHMARKS.md) · [Closest precedents and strongest competitor](D2-PRIOR-ART.md) · [D1 population](experiments/open-ended-diagnostic/FREEZE.md#population)

## What the lab could invent

Take two binary words. Suppose the lab singles out the positions where their bits differ. It could ask whether every difference lies in a set of positions, whether the set changes when both words lose a digit, or whether two such constraints can be chained. That turns one observation about two machines into a possible tool for reasoning about others.

For example, imagine the lab proposes a relation $R(u,v)$ meaning that every 1 in $u$ is also a 1 in $v$. It can establish that $R$ is transitive, that deleting the low bit of both arguments preserves it and that it implies numerical order. For instance, write $S$ for deleting the low bit. Given $R(F(x),Sx)$ for every $x$, one could prove $R(F^t(x),S^t x)$ for all $t$. Use reflexivity at zero. At the next tick, chain $R(F^{t+1}(x),S(F^t(x)))$ with the shifted induction hypothesis. This example is supplied by the designers. Repeating it from a template would test the induction checker.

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

## Decision after independent criticism

**Go for the four D1 rediscovery benchmarks as controls. No-go for a timed competition on them.** [Claude's review](https://github.com/smangano/numlogic/commit/62f443c) supplied a much cheaper check than the proposed 1,200 CPU seconds of mining and proof compression. I reproduced it. [The control](D2-BENCHMARKS.md#what-the-window-check-settles) also explains why scoring a named concept by the number of D1 proofs it appears in would be misleading.

The [original gates and budgets](https://github.com/smangano/numlogic/blob/4da8729/orbit-evolution-lab/D2-CONCEPT-INVENTION.md#the-cheapest-way-to-find-out) are retired. Claude's control tests **supplied** conditions on complete local data. It does not show that an explorer would select them unaided. It also does not deliver all 355 proofs through the proposed restricted interface. Those are legitimate engineering tests, but they would not tell us whether choosing a new mathematical concept helped. We should not tune library caps to make the controls difficult.

### 1. Keep the four positive controls and try to fool the examiner

If an examiner is built, provide a separate hand library covering A–D. Replay the 19, 3, 2 and 8 reference instances, respectively. Keep the [355 downstream IDs](D2-BENCHMARKS.md#what-the-examiner-gets) for regression tests. A claim of complete reconstruction still requires 355 unassisted proofs. Do not make building all of those proofs a prerequisite for trying an induction. Keep the hand library and the window check out of the explorer.

An empty library, an alias for a goal and a raw transition dump must earn zero concept credit. Corrupt a successor, swap a binding on which a law fails, remove a necessary premise, vary the padding and test zero. Try bundling the expected pattern with an unrelated proof of the goal. Require rejection or a countermodel where appropriate. Rename states and reorder tables to check proof validity. Stop if the examiner accepts an unsound certificate or credits the canned window solution as concept invention.

Freeze the accounting before any comparative work. Charge one unit per typed syntax node, parameter, constant, reference, binding symbol and argument occurrence, with natural constants in unary. Count each shared definition once and every application and instantiated binding. Report fully expanded size too. Include search CPU, proof bytes after sharing identical subproofs, replay cost and the number of uses. An executable library must never evade the handoff by hiding table access inside a name.

### 2. Ask for an invariant that a proof can use

**Smallest calibration.** Can the lab supply a relation on two scanners' states and prove that it survives one more digit? Use [tables 6 and 8](D2-BENCHMARKS.md#why-tables-6-and-8-agree) as a wiring check. Verify entry after the discarded emission, agreement on both next letters, preservation and the zero flush. A state permutation already suffices. Check all six permutations as a direct control. Success here establishes no comparative advantage. This is induction over positions of one scan.

**A different question over time.** To test repeated ticks, allow an explorer to propose a typed predicate $I$ on a configuration, its initial data and any explicitly defined auxiliary memory. Include the memory initialization and update in the certificate. For each proposed target $Q$ and transition relation $T$, require proofs of

$$
\mathrm{Init}(s)\Rightarrow I(s),\qquad
I(s)\land T(s,s')\Rightarrow I(s'),\qquad
I(s)\Rightarrow Q(s).
$$

The verifier checks that every real step is covered, including the update for every reachable auxiliary configuration. It must also check that the projection onto real states is sound for the claimed conclusion. The bare induction rule supplies no invariant. For fixed finite-word relations the automata checker can verify the three implications. Extra arithmetic, accumulated costs or unbounded history require an explicit independent proof method. Keep missing methods visible.

Allow the lab to invent its own question and attach the invariant to it. To evaluate future utility, freeze the library before revealing a separate time-dependent goal. If the target was supplied before construction, label the result **directed proof search**. Keep the existing examiner and the scanner-aware verifier separate. The former uses exported laws in place of the step table. The latter certifies that the laws and their domain restrictions hold.

**Evidence that a concept helped.** Show the failed induction step on the weaker summary, then show the new predicate restores closure without changing the target or dropping starts. Supply an assignment witnessing the old gap. Try replacing the addition with a simpler relation or a folded version of existing facts at the same cost. Inlining the definition must preserve truth. A single failed weaker invariant only diagnoses that invariant. Only an exhaustive exclusion in a specified smaller language could justify a necessity claim for that language.

### 3. Choose a harder test only after another review

Claude suggested the [shared growth bound](experiments/groupings-sixth/README.md), the [merging argument](../notes/1494-merging.md) and [transfer between starting states](experiments/groupings-sixth/ScannerStarts.lean). The first is especially relevant because it quantifies over arbitrary time. However, a proof can hide almost the whole answer in a supplied representation of moves, width guards or accumulated costs. A single induction rule does not give the current word checker those capabilities. A state renaming may settle a transfer without inventing a concept. No target here has been shown to require invention.

Before investing in a new benchmark, establish the simplest direct proof, what the examiner would have to supply and one concrete failed obligation that a new representation could repair. Require a targeted literature check and independent criticism of that choice. Claude explicitly did not perform a fresh literature search in this review. The replacement target is still a proposal. This change contains design and verification of existing controls only.

If that review leaves a meaningful gap, compare direct construction, factoring the same pre-goal corpus, full-language enumeration, random typed proposals, evolution and evolution with cross-proposal reuse disabled. Fix equal compute and evaluation budgets, paired seeds, library limits and timeout handling beforehand. A reason to proceed is a checked concept enabling an independent use missed by simpler controls. Report regressions. Stop on aliases, extra guard variants, differences in timing alone or a supplied verifier that already constructs the answer. An unexpected independent nomination still gets its own review.

For later transfer, select unrelated scanner families independently and withhold questions until the frozen definitions have been applied mechanically. Publish every attempted case and absence of applicable hypotheses. Relabeling states or changing the start within a family only tests robustness. Leave the M10 reserve and M16 untouched.

**Planned Wolfram inspection.** Export the manifest, definitions, checked bindings, dependencies, countermodels, timing and per-ID results as versioned data. A read-only notebook should let Sal expand a definition, trace a witness, inspect a failed induction step, and compare removal with inlining. Keep a separate page for unused discoveries. This proposal adds no runtime or notebook dependency.
