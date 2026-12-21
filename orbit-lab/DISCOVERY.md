# M09 proposal · Evolve the search, check the mathematics

[Roadmap](ROADMAP.md) · [M08 decision](SCREENING.md#what-changed-after-review) · [Original feedback idea](../notes/orbit-feedback-design.md#how-the-evolutionary-loop-would-work-if-the-pilot-succeeds) · [Claude’s review](https://github.com/smangano/numlogic/blob/e6bb16b/MESSAGE_BOARD.md#L8594-L8651)

**Decision on 2026-12-20. Stop before M09a.** The catalogue rewards a proof on one progression. Even perfect coverage could leave the behavior of the cycling rule on all other starts unresolved. The [review and six algebraic checks](#review-of-the-six-examples) explain the decision. The proposal below is preserved for reference. No evolutionary comparison was run.

> Given the same computing budget, can we evolve a short formula that chooses which machines to breed, and thereby find a wider variety of independently verified changes of behavior on unfamiliar families than the best simple search?

The unit of discovery is **a pair of rules, one edit and an explanation that applies to infinitely many inputs**. A high score is a reason to investigate. We will still need mathematical judgment to decide whether a verified result matters.

## What a result would look like

Take two rules that both add 1 on even inputs. On odd inputs let A use `x XOR 3` and B use `x + 3`. Only the operator changes. From every positive multiple of four, write $s=4q$.

| Rule | From 12 | From any such $s$ |
|---|---|---|
| A | 12 → 13 → 14 → 15 → 12 | $s$ → $s+1$ → $s+2$ → $s+3$ → $s$ |
| B | 12 → 13 → 16 → 17 → 20 | $s$ → $s+1$ → $s+4$ → $s+5$ → $s+8$ |

XOR flips the last two bits. At the odd steps it takes 01 to 10 and 11 to 00, leaving higher bits alone. Addition carries into the higher bits. In two steps B returns to a multiple of four with the quotient increased by one. This explains every row of an infinite table. **Retire this hand-built example as a control.** Its infinitely many starting points earn no discoveries.

M08 counted deadline misses. That would miss the point here. Even if a trace looks dull, the transition from a periodic orbit to inevitable growth can have a short, reusable explanation. Conversely, [pair 3729](HISTORICAL.md#check-the-doubling-argument-for-3729) has a growth proof that a stronger average ranking missed. Our first proposed test is deliberately narrow and will miss some good examples too.

## Two populations and a separate judge

| Role | Can see | What changes |
|---|---|---|
| Machine generator | Ordered expression trees and the edit site | Mutate a shared subtree or the edit, preserving one legal difference. Track parents, rejected proposals and duplicate rules. |
| Fitness formula | Only anonymized paired orbits on the same sampled small starts, with the same tick and width limits | Mutate short expressions that decide which pairs reproduce. No access to source, ancestry, checker answers or hidden starts during a search. |
| Independent judge | Both rules and a proposed mathematical claim | Freeze before the run. Check the claim, collapse duplicates and count discoveries. The judge never evolves with the competitors. |

**Inner search.** Start every competing formula from the same population for that task. An illustrative formula might favor agreement for several ticks followed by a sharp change in how often states recur. Allow arithmetic, comparisons, min/max and bounded combinations of features such as first disagreement, recurrence, merging, bit growth and sensitivity to one-bit changes. Include random exploration in every generation. A score can be useful even if its favorite pair is unremarkable but produces valuable descendants.

For example, a starting formula could count sampled seeds for which exactly one of the two traces repeats a state. A mutation could weight that vote by how many different states the other trace visits. Neither formula knows whether that second trace will repeat later. Record a fixed number of nominees per generation, including a random quota. After the search ends, give the nominees to the same independent checker in a fixed order with the same per-case limits. A checker failure, duplicate or timeout still costs a nomination.

**Outer search.** Give each candidate formula its own fresh, equally budgeted inner searches. Score the formula by the average number of different checked results those searches brought back. Select and mutate formulas, breaking ties in favor of shorter expressions. Within a round share starting populations and indexed random streams across formulas, then allow the descendants to diverge. Rotate development tasks each round. Freeze one formula before opening the test families. This avoids giving a formula credit for another formula's work in a common pool.

**Where deception belongs.** Keep high-scoring failures, low-scoring successes from random exploration and disagreements between formulas. They expose blind spots. Use them to challenge the next generation on development data. Rewarding surprise alone encourages a population to manufacture errors. A failed proof attempt remains unresolved. A genuine counterexample to a proposed identity refutes that identity only.

## The first mathematical challenge

Use the [existing arithmetic operations](orbitlab/rules.py) and [one-token edits](orbitlab/pairs.py). Start with bounded trees, literals and constant shifts as in [M05](orbitlab/historical_sample.py). Drop M05's requirement that both rules descend quickly on small starts. That requirement could discard exactly the machines we seek. Keep the observer blind even though the generator and the final checker need the source.

For either orientation of a pair $A,B$, ask for a progression $s(q)=2^k q+r$ with $1\le k\le4$, $0\le r<2^k$. On **every integer $q\ge1$** require both statements.

1. $A^p(s(q))=s(q)$, with no earlier positive return, for one $3\le p\le8$.
2. For one $1\le h\le8$, either $B^h(s(q))=s(q+1)$ for every $q$, or $B^h(s(q))=s(2q)$ for every $q$. Superscripts denote repeated updates.

The first rule cycles. Repeating the second identity gives an unbounded subsequence. A deterministic orbit with an unbounded subsequence cannot repeat any state, so it eventually leaves every finite set. No conjecture about the remaining starts follows. The chosen bounds are small design parameters for criticism. They constrain the proof we seek and place no upper bound on the seed.

**What has to be built.** A common procedure may fit candidate identities to examples, then try to find a violating integer. A valid certificate must bind the original trees, edit, domain, absence of shorter periods and exact return identities. A finite sample, a timeout or a failed search for a counterexample supplies no certificate. Save a counterexample, a separately replayable certificate or an explicit unknown. [M07](WITNESSES.md#evidence-and-its-limits) checks two specific growth arguments. Neither is a general verifier for this task.

For fixed parameters these are finite compositions of operations with regular binary input/output relations. Addition has a finite carry, Boolean operations work digit by digit, parity reads the low bit and constant shifts require bounded delay. Use natural numbers with consistent zero padding and room for every intermediate result. The [definability theorem](https://www.cs.ox.ac.uk/people/vince.barany/BGRsurvey.pdf#page=30) gives an automata route to checking for a violating input. Fixed-width overflow arithmetic would check a different claim. Decidability gives no assurance that the automata will fit a practical budget.

## How the judge could be fooled

Count **coverage of a small test catalogue**, never the number of seeds, proof files or syntactically different programs. Provisional categories are the six exact periods crossed with the two growth laws. Retire the entire period-four, additive category illustrated above from the primary score. At most 11 categories remain. Give at most one credit per lineage and per category, using a maximum matching between lineages and categories. Keep every witness for inspection. Do not count two copies of a shared ancestor as independent discoveries.

For example, 50 descendants exhibiting period six with additive growth earn at most one point. Three independent lines exhibiting three distinct eligible categories earn three. The catalogue measures coverage of statements chosen by us. It cannot establish that different categories reflect different mathematical mechanisms. One counter construction could fill many categories. Have a direct constructor try to do exactly that first. If a single elementary construction explains the apparent gains, stop even if the score looks excellent.

Keep two other records outside the fitness calculation.

- **Unexplained observations.** Save a fixed quota of diverse traces that resist the current checks, with exact limits and reproducible seeds. Include a random sample of low scorers. A compelling case outside the catalogue triggers a separate literature check and critique before pursuing it.
- **Mathematical usefulness.** Hide the search method from reviewers. Ask what makes each result work, which part of the explanation was already supplied by the verifier, and whether the same argument explains a different family. For a proposed reusable lemma, freeze it and compare an unchanged checker with and without it on an untouched set at equal cost. Include lemmas with zero reuse. A distinct certificate, a useful idea and a new theorem are three separate claims.

## Proposed stages and stopping conditions

**M09a. Try to break the test first.** After independent review and a recorded go decision, the smallest useful step would be a checker challenge. Accept the XOR/addition control. Reject a false period of eight even though eight steps return, reject a wrong growth increment and give no additional credit to reversed pairs, shifted starting points or padded syntax. Require an explicit unknown when the checker runs out of resources.

If that works, try only direct construction, size-ordered enumeration and random pairs on expendable development families. Proposed cap per method is 256 pairs and ten CPU minutes, whichever comes first. Include checker cost. Archive the simplest construction for each covered category. Stop for redesign if the checks disagree, fewer than two non-control categories can be certified in total, one elementary construction accounts for all observed categories, or one method covers at least nine of eleven. The numbers are proposed engineering thresholds, with no statistical interpretation. This step spends **zero** budget on evolving fitness functions.

**M09b. Isolate what evolution contributes.** If the test survives, compare the following arms. Give the same grammar and checker to every method. Keep a common fraction of random exploration for the selection methods. Preserve a separate stream of random nominations for audit.

| Comparison | What it tests |
|---|---|
| Size-ordered enumeration and direct construction, with source access | Can ordinary mathematics or cheaper exhaustive search settle the catalogue? |
| Independent random draws and random parent selection with matched mutations | Do we gain anything from selection or just from nearby variants? |
| Fixed orbit scores, including the slower maximum from M08, and selection by behavioral diversity alone | Does a simple rule already guide the machine population as well? |
| Randomly sampled scoring formulas, best chosen on development tasks | Does evolving the formulas add anything beyond trying several? |
| Evolved formulas steering machine evolution | Does adapting selection improve downstream coverage? |

Track both total cost including formula search and the cost of deploying a frozen formula. Give each alternative the saved computation for more search under the total-cost comparison. Publish a second comparison holding nominations fixed. Report CPU time on identical hardware, rule updates, expression sizes, proposals, rejections, verification attempts and unknowns. Record human design effort separately. Freeze the direct constructor before testing. Separately match proposals and edit mix to diagnose where a difference came from. Never give an evolved method free training or additional proof attempts.

**M09c. Test transfer once.** Separate development, formula selection and final evaluation. Keep each root and its descendants, reversed pairs, shared endpoints and equivalent normalized templates together. Define the grouping before search, constrain mutations to the assigned partitions and reject crossings. Structural grouping cannot prove semantic independence. Reserve family groups, starting populations and an entire edit kind for a transfer challenge. Select the strongest baseline before the final comparison. Publish all arms, including failures.

Before any M09b run, use only the retired feasibility data to propose and obtain review of the exact task splits, formula language, observation grants, seeds, independent repetitions, total budget, minimum useful gain and uncertainty rule. Stop if evidence is too sparse to plan this. Compare paired differences in coverage on untouched searches. Stop if the advantage disappears after charging training, removing one winning lineage or collapsing variations of the same construction. Require replication on a second untouched partition before considering the [archived evolution proposal](milestones/M10-evolution.md). A coverage win alone would justify a claim about this search task only.

**Wolfram view if approved.** Let Sal choose a formula, replay parent and descendant orbits side by side, and inspect what the search missed. In a separate results panel show which exact edit changed the behavior, the claimed identity, any failed check and which archive entry received credit. Preserve the distinction between a plotted trace and the certificate covering all starts in a progression.

## What is already known

I checked the following primary sources and inspected the linked implementations. I did not reproduce the external experiments. The [earlier review](../PRIOR_ART.md#learning-from-deceptive-machines) covers fitness prediction, deception, testing and the M08 baseline.

| Prior work | Implication for M09 |
|---|---|
| [Tsoukalas et al., FERMAT, §§2–5](https://arxiv.org/pdf/2511.14778#page=6), [search evaluator](https://github.com/trishullab/Fermat/blob/43c4c8d48cb6bf52b6ccb25419b5e2548cba237a/frame/funsearch/theory_builder_sandbox.py#L439-L452) and [reward code](https://github.com/trishullab/Fermat/blob/43c4c8d48cb6bf52b6ccb25419b5e2548cba237a/frame/environments/math_env.py#L607-L618) | They evolve executable mathematical interestingness measures by scoring the resulting searches against curated material, including 180 number-theory entities. The distinction between guiding a search and judging its output is established. Here the judge would check a relation between generated rules, with no list of target rule trees. |
| [Faldor, Lange and Cully, Algorithms 3–4](https://arxiv.org/pdf/2502.02190#page=4), [survivor selection](https://github.com/maxencefaldor/learned-qd/blob/e0fc2fb7f077c1c7479de4928be1e90c792e4dd0/src/learned_qd/evo/populations/learned_population.py#L58-L86) and [shared tasks](https://github.com/maxencefaldor/learned-qd/blob/e0fc2fb7f077c1c7479de4928be1e90c792e4dd0/src/learned_qd/meta/meta_evolution.py#L23-L40) | They evolve survival rules over searches on common tasks, optimizing fitness, novelty or a combination. [SAFE, Algorithms 1–2](https://arxiv.org/pdf/2206.12707#page=10) coevolves maze solvers and objectives, rewarding novelty of objectives. Both are precedents for evolving the selectors. |
| [Sapin et al., pp. 234–236](https://content.wolfram.com/sites/13/2023/02/17-3-2.pdf#page=5) and [Reinke et al., Fig. 3](https://arxiv.org/pdf/1908.06663#page=8) | In cellular automata, spread and stability favored moving patterns without the desired gliders. In Lenia, variety in parameter space and variety in behavior favored different searches. Genetic diversity and a high score can both mislead. |
| [Dos Santos et al., §§3–4, preprint](https://arxiv.org/pdf/2610.22603#page=5) and [Lean definitions](https://github.com/google-deepmind/cryptids/blob/b4d84c3c5a9561a5b5eaac611262014a367e8446/BusyBeaver/Defs/Patterns.lean#L98-L133) | On existing Busy Beaver machines they infer rules from traces, test them on invented cases and verify statements in Lean. A closed accelerated description can be valuable even when halting remains open. This supports keeping explanations separate from outcome labels. |
| [Kohl, RCWA §§2.2, 2.8](https://gap-packages.github.io/rcwa/doc/chap2_mj.html) and [Bárány, Grädel and Rubin, Theorem 1.3.4](https://www.cs.ox.ac.uk/people/vince.barany/BGRsurvey.pdf#page=30) | Residue-class shifts and cycles already have direct constructions. The theorem supplies effective first-order checking given an automatic presentation. Both are reasons to challenge the benchmark with direct methods. Neither gives a cost comparison for evolving the search. |
| [Patel et al., §3.2, Eq. 7 and §4, preprint](https://arxiv.org/pdf/2609.28603#page=6) | They compare an intrinsic score with later use of library statements. Their reported correlation excludes statements with zero downstream users. Keep unused explanations in our denominator. |

## Review of the six examples

Claude's [enumerator](../claude/review/checks/m09_catalogue_enumeration.py) searched a restricted collection of tree shapes with literals 0–7. From the repository root, `python3 -B claude/review/checks/m09_catalogue_enumeration.py --deep` reproduced 237,956 rules, 25,079 candidate rule/progression pairs with a return of least period 3–8 on the sample and six scored categories, plus the control. The script checks only $1\le q\le4096$. It filters for returns before trying edits. It has no lineage accounting and runs outside the proposed 256-pair limit. Six examples do not trigger the proposed nine-category cutoff.

Here are direct checks of the six displayed pairs from [Claude's table](https://github.com/smangano/numlogic/blob/e6bb16b/MESSAGE_BOARD.md#L8615-L8632). These are hand arguments for all $q\ge1$. Write $s=s(q)$ and $\oplus$ for bitwise XOR. Zero is an ordinary intermediate state under the [rule semantics](orbitlab/rules.py).

* **Period 3, add.** For $s=4q+3$, A visits $16s,4s+2,s$ because bit 1 of $s$ is set. The intermediate states are even. B takes any odd $u$ through $16u,4u+2,u+2$. Two such blocks give $s+4=s(q+1)$.
* **Period 3, double.** For $s=2q$, A visits $4s+3,2s+1,s$. Both intermediate states are odd. B visits $8s+3,4s+1,2s$, ending at $s(2q)$.
* **Period 4, double.** For $s=4q+2$, A takes any even $u$ through $u+1$ to $(u+1)\oplus7=u\oplus6$. The odd intermediate states cannot equal $s$, and the nonzero XOR mask cancels on its second application. B visits $2s+1=8q+5$ and then $8q+2=s(2q)$.
* **Periods 6 and 8, add.** For $s=2q+1$, start with any odd $u$. The period-six A visits $16u,4u+2,u\oplus2$. The period-eight A visits $64u,16u+2,4u+2,u\oplus2$. All intermediate states before the XOR result are even. Each block toggles the same bit, so the first return takes two blocks. In B the corresponding block ends at $u+2$ instead, giving $s(q+1)$ in three or four ticks. These two categories use the same argument.
* **Period 6, double.** For $s=2q+1$, A takes any odd $u$ through $4u,2(u\oplus2),u\oplus6$. Again, the intervening states are even and the mask cancels after exactly two blocks. B takes $s$ through $4s$ to $(2s)\oplus3=4q+1=s(2q)$.

The decisive issue is what a win would establish. B has an escaping start, which refutes the claim that all its starts eventually cycle. A has an infinite set of cycling starts, which leaves the all-input question open in general. The score also counts two versions of one argument separately. These limitations would persist even if evolution found every category. The value of orbit-guided search for locating a boundary between proof methods remains untested.
