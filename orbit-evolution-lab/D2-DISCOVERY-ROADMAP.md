# Can Orbit Evolution Lab invent a useful proof idea?

**Proposal for review after D2.20** · [Main roadmap](ROADMAP.md) · [Claude’s review of D2.20](https://github.com/smangano/numlogic/commit/954ec1a2)

A proof checker can tell us whether an argument works. Our question is **who supplied the idea that made it work?** For the next four milestones, record exactly what a person provided, what OEL proposed before seeing an answer, and what an independent checker verified.

Start with one public rediscovery problem. Then return to evolution, even if direct search wins that first comparison. Pause the addition of specialized proof templates copied from solved machines. This proposal authorizes no experiment, paid call or access to the sealed reserve.

| Stage | What we take away from the designer | Evidence we want |
|---|---|---|
| [D2.21](#d221) | The second measurement and the induction | A checked argument from the local laws on 40338 |
| [D2.22](#d222) | The specification of what to measure | A constructed concept that enables a checked proof step |
| [D2.23](#d223) | The choice of which earlier idea to reuse | A later proof that benefits from an unsuccessful ancestor |
| [D2.24](#d224) | The intermediate claims and proof strategy | An independently checked contribution outside the supplied strategies |

## Why change course?

- [M11–M15](ROADMAP.md#milestones) established that OEL can verify rich certificates and recover known proofs within supplied structures. [D1](experiments/open-ended-diagnostic/README.md) showed how many generated observations can have just a few elementary explanations.
- [D2.3](milestones/D2-proof-memory.md) raised coverage from 6 to 12 of 36 claims with memory. A direct search with no history subsequently recovered all six gains. A proof that mentions an old result tells us little about the value of keeping it.
- [D2.4](milestones/D24-evolution.md) gave guided evolution 12 successful runs out of 24. Enumeration, random search and ordinary evolution each had 8. Two individually insufficient conditions combined on Ratio. Random search alone solved Phase. Both random and guided search solved four distinct tasks. Preserve both sources of ideas.
- D2.7–D2.12 produced [clocks](milestones/D28-clocks.md) and [checked limits on particular readers](milestones/D211-gaps.md). [D2.15](milestones/D215-transfer.md) transferred a proof generator without transferring the missing mathematics. [D2.19](milestones/D219-obligations.md) showed how every lemma can appear indispensable while an assumption carries most of the proof.
- [D2.20](https://github.com/smangano/numlogic/blob/954ec1a2/orbit-evolution-lab/milestones/D220-search.md) recovered two insertions and a counter. People supplied the search families, the height and the double induction. In [Claude’s comparison](https://github.com/smangano/numlogic/commit/954ec1a2), 14 of 106 tables admitted paired counters. A search for prices with at most three states also succeeded on 13 of those 14. The exception was 40338, the source of the idea. Choosing between these cheap searches would tell us very little.

## D2.21

### Can OEL turn local laws into a proof?

Use 40338 as **rediscovery only**. Write $F$ for one tick. The goal on the relevant inputs is to reach a value that returns after four ticks. The [known argument](../notes/40338-termination.md#proof-outline) extends this to all natural numbers. Record the supplied entry argument separately.

Give the search the six rows, the domain $x\bmod 4\in\{1,2\}$, closure, and the checked D2.20 definitions and laws on that domain.

$$
F(V(x))=V(F(x)),\quad F(W(x))=W(F(x)),
$$

$$
D(F(x))\le D(x),\quad D(V(x))=D(x)+1,\quad D(W(x))=D(x).
$$

At 65, insertion gives $V(65)=521$ and $W(65)=526$. The counter reads 4, 5 and 4 on 65, 521 and 526 respectively. Removing the first block gains one unit of progress. Removing the second gains none. Waiting for another block can also change the size of the number.

**Isolate the missing step.** Supply the four small returns, the rule that a return lifts through a commuting insertion, and the explicitly credited premise `wait`. It says that some future value, possibly the current one, is below 8 or is $V(y)$ or $W(y)$ for an eligible $y$. Ask OEL to construct the argument that these events force a return. Require it to state any further premises it needs.

**Withhold the answer.** Hide the reference proof, its auxiliary names, the height function, the statement of `boundH`, and the structure of the induction. Giving the bound as a goal would reveal what to measure. The proposer sees only the agreed inputs. Freeze its definitions, proof, premises and search history before opening the separate completion library. This public example can test the procedure even though the designers know the solution.

**Control and verdict.** Enumerate measurements and orders in a fixed order using the same primitives, including the option to compare two quantities lexicographically. Check that a hand answer is expressible in a separate positive control. Log missing expressiveness separately from a search miss. Distinguish three outcomes.

1. **Conditional argument.** Lean checks the generated implication. List every outstanding premise. This is partial progress.
2. **Completed rediscovery.** Independent Lean proofs discharge every premise, including `wait`, without invoking the target or a result proved from it. Credit any library or human contribution separately. Check the four-tick statement itself, since general eventual repetition is weaker.
3. **Autonomous completion.** The search supplies the missing proofs too. List the starting facts that were still given.

**Negative control.** A bound on the value or binary width along an orbit already gives eventual repetition by finiteness. Treat an unsupported bound of this kind as open, even if the downstream induction checks. [D2.19 demonstrated this shortcut](milestones/D219-obligations.md#why-both-40338-proofs-lose-every-deletion). A bound earned by an independent argument deserves credit. A count of indispensable lemmas cannot settle that distinction.

Keep a direct solution if it works. If the language cannot express the reference proof, repair that specific defect once. A miss after calibration identifies a concrete failure for the next search.

**Prior work to test against.** [Syndicate, §6.1](https://arxiv.org/pdf/2404.05951#page=18) already compares ways of coupling a ranking function with its supporting invariant. [Lin and Rümmer, Theorem 1 and Lemma 1](https://arxiv.org/pdf/1606.01451#page=8) give conditions for reasoning with a progress relation. Their equivalence assumes each start has finitely many reachable configurations. For a deterministic integer orbit that assumption would already settle eventual repetition. Check whether a reduction on the block events avoids assuming this. Compare the [earlier OEL sources](../PRIOR_ART.md#orbit-evolution-lab) and ask for an independent derivation before implementing the test. No originality claim follows from this proposal.

## D2.22

### Can evolution invent what to measure?

Let individuals propose definitions, conjectures, partial arguments and proof procedures. Start with arithmetic and Boolean operations, folds that read digits while updating a state, comparisons, composition, conditions, ordered pairs and bounded observations of a trajectory. Record the semantics and limits of each primitive. Exclude shortcuts that return a named machine’s solution.

Give each method the same mixture of easy, intermediate and difficult public tasks. Keep independent random arrivals alive for a fixed initial period. Preserve promising unfinished work under the [existing nomination rules](ROADMAP.md#what-persists-across-phases). Review nominations between phases and label any human or AI intervention. A protected idea can remain available without earning discovery credit.

Compare fixed enumeration, random search and evolution. A candidate earns a worked example when a verified, nontrivial step uses a concept the search constructed. Show the failed attempt it repairs, and try the best simpler construction. Keep reverse wins such as Phase. A renamed definition or a better score alone is insufficient.

## D2.23

### Does an unsuccessful attempt help a later proof?

Freeze a source set and separate target tasks by family. Let the search choose what to keep and retrieve. Compare four methods with matched total budgets, including the cost of generating, checking and retrieving reusable material.

| Method | Access to previous work |
|---|---|
| Direct enumeration | Fixed order, fresh start |
| Independent random search | Fresh draws |
| Evolution without persistent memory | Inheritance within a run, reset between tasks |
| Evolution with persistent memory | Same operators plus access to checked source discoveries |

For each apparent gain, trace the path from the unsuccessful source attempt to the later proof. Replay the search with the relevant item withheld and with an equal-sized collection of unrelated true statements. Keep seeds and budgets paired. Check whether direct strengthening recovers the same result. Distinguish a proof that used the item, a search that benefited from access to it, and a repeatable gain across tasks. Record saved time separately from added coverage. Never count open claims as facts.

## D2.24

### Can the lab choose a strategy we did not supply?

Give OEL the machine definition, goal, public primitives and eligible prior knowledge. Withhold the decomposition, measurements and proof strategy. Before the run, list supplied strategies and freeze the strongest direct comparison, including trying every inexpensive existing plan. Preserve the exact inputs, proposed ideas and order of discovery.

Assess complete proofs against the stated goal. Keep a second record for independently verified results outside it, such as an unexpected equivalence, an invariant or a limitation on a whole proof method. Freeze an unexpected claim before interpreting it, then pause for a literature check and independent criticism. Keep a useful side result even if the original goal remains open. Report the original outcome unchanged.

## Decisions before scaling

Keep three questions separate in every report and Wolfram view.

| Question | Evidence |
|---|---|
| What mathematics did OEL contribute? | A precise checked statement, a comparison with prior work, and an account of who supplied each step |
| Did evolution help? | Additional and lost results against the strongest simpler method at matched cost |
| Did knowledge accumulate? | A trace from an earlier discovery, controlled removal and independent replay |

Allow **one frozen comparison and at most one targeted revision per milestone**. Specify tasks, budgets, seeds, controls and stopping rules before each comparison. Report the original result alongside any revision. Use fresh tasks for confirmation after feedback. A single significant contribution warrants review even if average performance is flat.

Reconsider the evolutionary approach if, across substantially different families, direct methods recover all useful results, memory adds no measurable benefit, and the essential ideas still come from the designers. Retain useful deterministic proof tools. A miss on 40338 alone cannot justify that conclusion.

Keep [M16](milestones/M16-transfer.md) conditional on an identifiable capability worth testing on unfamiliar families. [M17](milestones/M17-feedback.md) needs a reliable way to evaluate evolved fitness. [M18](milestones/M18-campaign.md) needs evidence that scaling is worthwhile, with measured costs and reproducible restarts. Each remains a separate decision under the [research rules](../AGENTS.md).
