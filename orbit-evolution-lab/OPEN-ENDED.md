# Let Orbit Evolution Lab choose the questions

**Revised after [Claude’s review](https://github.com/smangano/numlogic/commit/3aa923d) · 29 December 2026**

[One-hour diagnostic](OPEN-ENDED-DIAGNOSTIC.md) · [Prior art and comparison](OPEN-ENDED-PRIOR-ART.md) · [Roadmap](ROADMAP.md) · [Existing referee](REFEREE.md)

**Proposed next step.** [D2](D2-CONCEPT-INVENTION.md) isolates concept invention. [Four arguments from D1](D2-BENCHMARKS.md) supply a retrospective test. [Prior work](D2-PRIOR-ART.md) motivates testing a direct competitor first.

Give the lab a world of small integer machines and the means to do mathematics in it. Let it decide which machines belong together, what to observe, which questions to pursue, which examples would distinguish two explanations, and which tools to keep. **The unit of work is a question with a history.** A theorem, a counterexample, an illuminating definition and a better way to ask the next question are all possible outputs.

**The proof checker may end up choosing the mathematics.** If a program proposes a striking relationship but the checker can only handle familiar rankings, selecting successful proofs will discard the relationship. Conversely, a better checker can do little if the generator produces only trivialities.

The [one-hour diagnostic](OPEN-ENDED-DIAGNOSTIC.md) recorded each question before filtering. [D1 exhausted its small grammar](experiments/open-ended-diagnostic/README.md). Its checker covered 1.43% of surviving questions. The pilot used one enumerator. The four-way comparison, evolving priorities and experiments on long-term reuse remain deferred. The frozen experiments, M10 reserve and conditional M16 transfer study are unchanged.

## A small example of the difference

Consider four rows from a [known calculation on 1494](../notes/1494-merging.md#what-is-a-column).

| Input | First tick | Second | Third |
|---|---:|---:|---:|
| 4 | 14 | 29 | 5 |
| 5 | 1 | 3 | 0 |
| 6 | 1 | 3 | 0 |
| 7 | 14 | 29 | 5 |

A search for a particular growth bound can pass over this table. An explorer could notice that two pairs coincide, ask what the pairs have in common, then investigate what happens when identical higher bits are added to both inputs. For example, replace 4 and 7 by 12 and 15, then by 20 and 23. One possible next question is whether a finite record of the scanner states crossing the cut between the low and high bits explains the coincidences.

We already know a theorem. For every pair of natural numbers $y,t$,

$$
F^{3+t}(4+8y)=F^{3+t}(7+8y).
$$

[The proof](../lean/SmallMachine1494Merging.lean#L201-L203) relies on the same sequence of states entering the high bits. Four rows alone cannot justify the quantifiers. The **question** about shared extensions, the **representation** by states at a cut and the **law** about all higher bits are three different contributions.

This is an illustration written by us. No such exploratory run has taken place. Keep this example, the test for shared extensions, the cut statistic and the known proof out of the initial population. If the developers explicitly supply any of them later, label that run assisted. The same principle applies to 11286, the 91 released patterns and every prior target.

## Where the human choices end

| Fixed for one run | Open to the lab |
|---|---|
| A versioned universe, data types, machine semantics, allowed operations, proof kernel, resource and disclosure rules | Select or construct machines, partition them into families and invent coordinates or observables |
| Ordinary mathematical operations and ways to build statements | Choose variables, relations, quantifiers, hypotheses, exceptions, conjectures and competing explanations |
| A costed interpreter and ways of checking derivations | Choose the next observation, proof attempt or refutation, invent derived procedures and change priorities |
| An immutable evidence record, reserve for fresh proposals and audit boundaries | Nominate helpers, revive abandoned questions and propose new criteria for spending the next phase |

The starting vocabulary and the price of each operation are substantial human biases. A finite grammar also limits what can be said. Publish both and distinguish inventing a reusable abbreviation, inventing a measurement expressible in existing operations and **requiring a genuinely new primitive**. The last case is a recorded request to extend the language at a phase boundary. Admit a new primitive only with independent semantics, tests, a checked translation or an explicit restriction on what can be proved. The lab can propose changes to how it allocates attention. It cannot redefine truth or alter its own audit.

## Architecture

The diagram shows the longer-term design. The diagnostic needs only a fixed generator, tests, a record of all proposals and a way to ask which claims the current proof tools can handle.

```text
Machine generator G     Circuit or table B     Observations O     Proof history P
        └──────────────────────────┬───────────────────────────────┘
                            working library
                                   ↓
              build concepts, questions and rival explanations
                                   ↓
                 choose a test, a proof or a counterexample
                                   ↓
            ┌────────────── independent replay ───────────────┐
            ↓                                                 ↓
     conjectures, failures,                            checked facts,
     unresolved obligations                            witnesses and rules
            └────────── revise, combine, reopen ──────────────┘
                                   ↓
                 freeze a snapshot for outside assessment
```

### 1. Give the lab objects it can transform

Start with the [existing scanner semantics](oel/scanner.py). A table has three states, two rows per state and a silent zero tail. A tick reads low bits first, discards the first emitted bit and flushes with two zeros. Validate generated tables independently. Preserve the distinguished initial state and the untrimmed word when it matters. Give a run the generation rules and an unlabelled development population. Do not expose machine numbers as numerical features, known difficulty, published answers or filenames.

The four inputs are views. **G** describes how an object was built and which changes to its construction are possible. **B** exposes transition rows or a Boolean realization. **O** exposes requested observations with their exact inputs and horizons. **P** exposes the proof attempts available *at that time*, including broken obligations. For a cold start, P is initially empty. Archive-assisted runs may read a dated history with a manifest of what it reveals. Never mix their results.

Extend the [typed program language](protocol/LANGUAGE.md) in a new version. Allow finite products, lists, predicates, relations, composition, bounded folds, abstraction over constants and common subexpressions, and quantification with explicit domains. Expressions produce data. Formulas state claims. A quantified formula need not have an executable decision procedure. Thus the lab can ask questions beyond the current referee. Every definition has a type, parameters, body, expansion cost and examples. Keep definitions acyclic at first. Later admit recursion with a checked termination argument.

Reading low bits first biases the search. It does not force finite memory in the mathematical model. For example, the [existing fold](protocol/productions.json#L97-L193) can count ones in one register and bits in another. Testing whether twice the first equals the second recognizes equal counts of zeros and ones. On words consisting of zeros followed by ones, each different positive number of initial zeros requires a different state, since appending just that many ones accepts only that length. The [implemented interpreter](oel/interpreter.py#L70-L105) caps resources. Record separately whether a measurement can be expressed, executed within the cap and proved correct.

### 2. Evolve questions separately from answers

A proposal can begin with a fresh expression, a disagreement, a proof obligation, an unexpected collision, a regularity across several records or a counterexample. General operations include abstracting a repeated term into a function, changing the variables held fixed, comparing functions, composing relations, swapping quantifiers, weakening assumptions and asking for a converse. Keep an independent stream of questions generated without any observed anomaly. Expose these choices as editable programs built from the same safe operations.

Store each question with its scope, parent records, origin of each ingredient, tentative explanations, proposed tests and the result that would distinguish the explanations. A question can remain open with no candidate answer. Change a domain or a hypothesis and it becomes a linked new question. Keep any examples it lost. A narrower theorem can be valuable in its own right.

When rivals predict different outcomes, choose a small witness on which they disagree. Record both predictions and the evidence for each rival before looking. Give no credit for manufacturing an exception solely to separate them. Freeze a proposed family and its membership rule before testing a generalization on fresh members. Defining a family as exactly the machines satisfying the law gives no evidence of reach. Identical answers on all samples justify sharing evaluation work. Preserve distinct definitions until equivalence is established.

### 3. Keep the search from settling on one taste in mathematics

**Deferred until the diagnostic shows a reason to change selection.** A later experiment could rotate the following queues with equal charged work after reserving **10%** for fresh independent proposals. Protect each fresh entrant through a first affordable test. These are provisional engineering choices. Log unused capacity and assign it by rotation.

- **Explanation.** Compare with what already follows from the scanner semantics. Prefer a smaller description that predicts fresh development observations after paying for definitions, constants and exceptions. Record the claimed domain and actual test coverage separately.
- **Disagreement.** Prefer tests that separate plausible alternatives or distinguish previously indistinguishable tools. Treat ties alike. Four timeouts contain no such distinction.
- **Reach.** Pursue relationships spanning different constructions, and proposed generalizations that survive new cases. Penalize vacuous guards, lookup tables and relabelings. Preserve rare exceptions.
- **Reasoning.** Try short derivations and seek counterexamples. Save verified subgoals even when the parent fails. Reopen a stalled question when a matching definition, fact or method arrives.
- **Dormant ideas.** Revisit unusual or nominated items with no immediate payoff. An independent allocator limits places per lineage. A program cannot protect itself or its descendants by nominating them. Include a matched random sample from the same age and complexity range.

The queues allocate effort. None sets a minimum score for a mathematical result to be retained. A policy may later learn a mix or propose a new queue on development data. Compare it with the unmodified schedule. No access to future assessments.

### 4. Make evidence independent and reusable

Use an append-only store of typed records. Record the statement in full, machine semantics, inputs, origin, event time, costs, proof dependencies, replay command and result. Distinguish three trails through the records.

| Trail | What an edge means |
|---|---|
| Origin | This idea was generated from those parents, including human hints. |
| Proof | The checked derivation actually depends on this earlier fact. |
| Experiment | Withholding an item changed what a matched run found under a stated budget. |

Keep a speculative library for definitions, hypotheses, failing examples and partial procedures, and a checked library for replayed evidence. A failed proof of a universal statement leaves it open. A valid counterexample refutes it. A bounded search certifies precisely its finite domain. A failed sufficient test may refute only the proposed certificate. Preserve unsupported claims and distinguish them from resource failures. For universal proofs record the trusted base, including any reliance on native computation. Inspect the statement and assumptions as well as the proof.

Give the lab **generic exits to proof**. Initially use exact witness replay, finite exhaustive checks with explicit scope, and proof terms built by instantiation, rewriting, case analysis, composition and induction over words or naturals. Require checked semantics for any translation. A new tactic is an untrusted program producing a derivation. Only a separate checker can admit the result. Keep the powerful existing specialist procedures as labelled optional tools. Track what never reaches any checker. If only questions resembling old certificates get attention, the referee is silently choosing the agenda.

Retain every distinct artifact in cold storage with deduplicated evidence and a fixed storage budget. Pause cleanly on exhaustion. The active set is smaller. Protect nominations by OEL, Sal and independent reviewers across phases, including ideas with zero wins. Keep nomination reasons and timestamps. Give humans a read-only [Wolfram](wolfram/README.md) view of the tree of questions, changed assumptions, small counterexamples, evidence, unused ideas and the effect of removing a helper. Human nominations affect a separately labelled continuation. Preserve the original unassisted checkpoint.

## Two ways to read the results

### A. Did anything worth knowing emerge?

Freeze the record. First show reviewers the statements, definitions, hypotheses and examples, hiding origin, checker coverage and proof status. Include discarded ideas. Record judgments before revealing the evidence and the sealed expectations. Codex and Claude know the project’s results. Hiding labels cannot make their judgments independent of that history. Invite a reader who has not seen the outputs to assess a shuffled sample. A counterexample to a serious conjecture or one unexpected theorem can matter even if it never helps a second proof.

**What did a new definition buy?** Keep the original formula as well as the abbreviation. Check whether a definition separates two machines that every cheaper or equally costly base expression treats alike on the same probes. Count its full body. Claim separation only for an exhaustively covered cost range. If the body itself belongs to that range, it already makes the distinction. A second test fixes a statement that does not mention the definition and repeats the proof search with and without access to it. Report costs, proofs and misses at equal budget. A speedup measures practical utility. It cannot establish mathematical novelty or necessity.

If something looks significant, pause that line for the [project review](../AGENTS.md), search its own mathematical terminology and ask whether the result follows directly from prior work. Report four judgments separately — truth and scope, originality, mathematical interest, and what the program actually supplied. A change of notation can be useful engineering. A new-to-us conjecture remains a conjecture. No numerical score establishes novelty.

### B. Does a component help discovery under a limited budget?

**Later audit only.** It cannot train or rank the explorers. Freeze their libraries first. An independent generator then supplies a common collection of answerable questions on previously untouched families. Use a committed generation rule, exclude equivalents and descendants across splits, and report questions outside checker coverage. Keep [the M16 grouping precautions](milestones/M16-transfer.md). Three starts on one scanner count as one family. This measures transfer within the audit’s vocabulary. An audit that misses an unforeseen discovery has no veto over A.

For the open exploration itself compare a simple size-ordered theory builder with retries, fresh random typed edits, retrieval of whole earlier solutions and the evolving agenda. Give them the same initial language and tools. For a controlled comparison of agendas, replay the same frozen pool of questions with different schedulers. That isolates allocation only. To test question invention, allow independent pools and compare blind assessments and later common outcomes. Keep fresh generation and within-run learning available in every applicable arm. Record total CPU, peak memory, solver work, proof checking, storage and any model use. Charge for failed proposals and library construction as well as successful calls.

**A test for a late partnership.** Before later work is visible, nominate a dormant idea A. If an independently derived partner B becomes available, start fresh solvers from the same clean checkpoint with neither item, A only, B only or both. B must make sense without A. Otherwise treat the pair as a bundle. Remove aliases, derived records, hints and trained state carrying the withheld information. Allow rediscovery and log it. A fresh solver measures the value of access. Testing whether discovering A changed the subsequent research path requires rerunning from before A first appeared.

For each arm let $Y$ count independent families with at least one newly answered common question backed by the required evidence. Report the actual cases gained and lost, costs and the interaction

$$
Y_{AB}-Y_A-Y_B+Y_{\varnothing}.
$$

A positive interaction alone can arise when single items interfere. Check whether the pair adds a result over **both** singles and the empty library. Compare with matched random retention and direct composition. Confirm a retrospectively noticed pair on new continuations. One success establishes an example under those conditions. A general claim needs replication across families and seeds. If direct search does as well, keep the mathematics and drop the advantage claim.

## Smallest useful next step

Follow the [one-hour diagnostic protocol](OPEN-ENDED-DIAGNOSTIC.md). A hidden list of known results lets us notice questions that never appear. Check each proof method on true statements just inside and outside its scope, then report coverage by expression cost. Preserve claims with a few observed exceptions for inspection alongside the proofs. These [four refinements](https://github.com/smangano/numlogic/commit/ac803a8) help distinguish a limited vocabulary, a short search and a gap in verification. The first run cannot decide whether evolution works.

If the main losses happen before testing, examine the language and generation order. If promising claims lack a route to proof, use those claims to choose a checker. If useful questions are present but rarely receive time, compare scheduling policies over that same pool. Keep the longer-term aim of inventing new questions even if the enumerator finds nothing.

## What would need building

| Reuse | Add after review |
|---|---|
| [Interpreter](oel/interpreter.py), [table evaluator](oel/scanner.py) and [grammar](protocol/LANGUAGE.md) | Versioned definitions and formulas, generic question edits and rival predictions |
| [Producer and checker](oel/driver.py), [Lean coverage](../lean/OELCoverage.lean) and [attempt records](oel/record.py) | Generic proof interface, scope and assumption checks, independent counterexample replay, three kinds of links |
| [Earlier search policies](oel/grouping_policy.py), [proof history draft](protocol/proof-history.draft.json) and [Wolfram views](wolfram/README.md) | Multiple queues, protected and random recall, frozen snapshots, blinded review and paired replays |

The first engineering risk is a rich language with only narrow ways to verify its claims. Measure this before adding reinforcement learning or evolving a scoring function. If almost all useful ideas die at translation, improving selection will mainly get them there faster.
