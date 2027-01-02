# Can Orbit Evolution Lab invent a useful proof idea?

**Proposal for review after D2.20** · [Main roadmap](ROADMAP.md) · [D2.20 review](https://github.com/smangano/numlogic/commit/954ec1a2) · [Claude’s objection to the original D2.21](https://github.com/smangano/numlogic/commit/ac5d71f5)

A proof checker can tell us whether an argument works. Our question is **who supplied the idea that made it work?** For the next four milestones, record exactly what a person provided, what OEL proposed before seeing an answer, and what an independent checker verified.

Start with one public rediscovery problem. Then return to evolution, even if direct search wins that first comparison. Pause the addition of specialized proof templates copied from solved machines. This proposal authorizes no experiment, paid call or access to the sealed reserve.

| Stage | What we take away from the designer | Evidence we want |
|---|---|---|
| [D2.21](#d221) | The measurement that bounds repeated blocks | A checked bound on consecutive removable W blocks on 40338 |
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

### Can OEL find a measurement that bounds repeated blocks?

Use 40338 as **rediscovery only**. Write $F$ for one tick. The goal on the relevant inputs is to reach a value that returns after four ticks. The [known argument](../notes/40338-termination.md#proof-outline) extends this to all natural numbers. Record the supplied entry argument separately.

Give the search the six rows, the domain $x\bmod 4\in\{1,2\}$, closure, and the checked D2.20 definitions and laws on that domain.

$$
F(V(x))=V(F(x)),\quad F(W(x))=W(F(x)),
$$

$$
D(F(x))\le D(x),\quad D(V(x))=D(x)+1,\quad D(W(x))=D(x).
$$

At 65, insertion gives $V(65)=521$ and $W(65)=526$. The counter reads 4, 5 and 4 on 65, 521 and 526 respectively. Removing the first block gains one unit of progress. Removing the second gains none. Waiting for another block can also change the size of the number.

**Why the original test was too easy.** We first proposed withholding the induction. [Claude’s Lean proof](../claude/review/checks/oel-roadmap/Depth.lean) shows that the supplied symbols already suggest one. Count the consecutive copies of $W$ that can be stripped from a value. For example, $W(65)=526$ and $W(526)=4213$, so 4213 has at least two removable copies. The question is whether one fixed start can accumulate arbitrarily many.

**Revised target.** Give the reduction to OEL. Ask it to find a measurement and prove the following bound for 40338. Write $A$ for all natural numbers congruent to 1 or 2 modulo 4. The bound may depend on the start, but must work at every future tick.

$$
\forall x\in A\quad \exists K\in\mathbb N\quad
\forall t,k\in\mathbb N\quad \forall y\in A,\qquad
F^t(x)=W^k(y)\ \Longrightarrow\ k\le K.
$$

The [reduction](../claude/review/checks/oel-roadmap/Depth.lean) uses the four small returns and a second premise, `wait`. From an eligible value some future value, possibly the current one, is below 8 or is $V(y)$ or $W(y)$ for an eligible $y$. Each V removal lowers the counter. Between such drops, another W consumes one unit of the remaining depth allowance. The reduction needs a bound for every eligible start because a V removal can restart the argument on a new value. Keep `wait` as a separate target and credit any supplied proof of it.

The Lean example `laws_insufficient` demonstrates the gap. On pairs, let both the tick and $W$ add one to the first coordinate. Let $V$ add one to the second and take the second as $D$. The abstract laws and waiting property hold, with no small objects, yet no pair returns. The search must exploit the actual scanner rows.

**Withhold the explanation.** Hide the reference proof, its auxiliary names, the height function and the statement of `boundH`. Give the proposer only the agreed inputs. Freeze its definitions, proof, premises and search history before opening the separate completion library. This public control can test the procedure even though the designers know the solution.

**Control and verdict.** Enumerate candidate measurements and supporting invariants under fixed limits. Use the same primitives in each arm. Check that the proposed language can express the reference measurement in a separate control. A hand-written reference solution can diagnose a limitation but cannot win the search.

1. **Conditional implication.** Record every premise, including bounds on depth, value or width. A conditional implication alone earns no discovery credit. [D2.19](milestones/D219-obligations.md#why-both-40338-proofs-lose-every-deletion) shows why deleting indispensable steps can miss a shortcut.
2. **Completed rediscovery.** OEL supplies a measurement and an argument for the depth bound. Lean checks it and all remaining premises are discharged independently, without invoking the target or its consequences. Credit any library or human contribution separately.
3. **Autonomous completion.** The search proves its own supporting claims too. Report the depth bound, waiting claim and all-input four-tick theorem individually. The last also requires entry and an instantiation of the abstract reduction on the scanner.

If the search misses, report the first failure. Could it express the reference measurement, generate a useful candidate, prove the effect of W, or establish a bound along all ticks? Keep any working direct construction. Move on to the comparison in D2.22 after the permitted revision.

**Prior work to test against.** [Syndicate, §6.1](https://arxiv.org/pdf/2404.05951#page=18) already compares ways of coupling a ranking function with its supporting invariant. [Lin and Rümmer, Theorem 1 and Lemma 1](https://arxiv.org/pdf/1606.01451#page=8) give conditions for reasoning with a progress relation. Their equivalence assumes each start has finitely many reachable configurations. For a deterministic integer orbit that assumption would already settle eventual repetition. Check whether a reduction on the block events avoids assuming this. Compare the [earlier OEL sources](../PRIOR_ART.md#orbit-evolution-lab) and ask for an independent derivation before implementing the test. No originality claim follows from this proposal.

## D2.22

### Can evolution invent what to measure?

**Fourth checkpoint complete · [D2.22d results](milestones/D222d-price-windows.md)** · [Notebook](wolfram/D222dWindows.nb). The direct calibration of Claude's proposed combination rules out every reader with up to three reachable states at horizons one through eight on five public machines. The remaining three shapes on 13820 all fail the direct comparison at eight. They have finite fits for the combined rule there. The graph and circuit checks left the general statements unresolved. No win, further search or D2.23 launch. See the [independent memory critique](D223-RESEARCH-NOTE.md) and [review decision](https://github.com/smangano/numlogic/blob/60eb5833/MESSAGE_BOARD.md#L27108-L27116).

**Third checkpoint complete · [D2.22c results](milestones/D222c-rediscovery.md)** · [Notebook](wolfram/D222cRediscovery.nb). With the direct width return rule withheld, two permutations of anonymous Boolean features gave a 14-value k-induction argument on 14247. Lean checked both that and the direct 18-tick return. The counterexamples show why the permitted vocabulary forces the full conjunction at fourteen. This teaches us what the representation supplied. No extra family, no evidence of a need for learning over direct k-induction, and no D2.23 launch.

**Second checkpoint complete · [D2.22b results](milestones/D222b-splits.md)** · [Notebook](wolfram/D222bSplits.nb). Guided memory splitting recovered ceilings for 315 and 28706 using fewer states than random splits. Random recovered both, size order also recovered 28706, and neither proof moved beyond the warm-up family. On the ten common misses the guided method cleared the short sample more often, without translating that advantage into an all-input proof. Stop here. Any future evolution proposal needs a stronger reason to reward intermediate progress. The D2.23 condition remains unmet.

**First checkpoint complete · [D2.22a results](milestones/D222-baseline.md)** · [Notebook](wolfram/D222Baseline.nb). On the 30 public tasks, enumeration and the two direct controls together established 13 ceilings. Lean excludes the supplied price language on 14 more tables. Among the five literal missing-bound problems, one direct proof and four exclusions leave no coverage gain available from merely changing search order. The [review](https://github.com/smangano/numlogic/commit/547a3fea) closed the three remaining tasks in that language. Four-state memories reach two more outside it. A useful next comparison needs all-input proofs that go beyond these direct controls. The evolutionary comparison below remains proposed.

**Decision for Sal before implementation.** My proposed first comparison uses locally generated programs. We supply the language and search operators. The programs choose what to construct. A language model proposing new definitions would be a different experiment, with a different attribution of credit and its own authorization. Nothing in this plan enables paid calls.

Let individuals propose definitions, conjectures, partial arguments and proof procedures. Start with arithmetic and Boolean operations, folds that read digits while updating a state, comparisons, composition, conditions, ordered pairs and bounded observations of a trajectory. Record the semantics and limits of each primitive. Exclude shortcuts that return a named machine’s solution.

Select a public task set by a rule fixed independently of which methods succeed. Include a family unused in designing the language. Publish the whole set and every outcome. Give each method the same tasks. Keep independent random arrivals alive for a fixed initial period. Preserve promising unfinished work under the [existing nomination rules](ROADMAP.md#what-persists-across-phases). Review nominations between phases and label any human or AI intervention. A protected idea can remain available without earning discovery credit.

Compare fixed enumeration, random search and evolution. A candidate earns a worked example when a verified, nontrivial step uses a concept the search constructed. Show the failed attempt it repairs, and try the best simpler construction. Keep reverse wins such as Phase. A renamed definition or a better score alone is insufficient.

**Proposed decision after D2.22.** On every apparent win, give direct enumeration ten times the original budget as a separate challenge. Repeat with fresh seeds. Proceed to D2.23 only if a checked concept contributes on a family outside the design set, recurs on a fresh run and survives the larger direct comparison. If no example qualifies after one revision, pause this evolutionary comparison and review the evidence. Preserve any mathematical result regardless of which method found it. This budget test measures search performance. It cannot establish that enumeration could never find the concept.

## Offline rule examiner

**D2.22 decision · pause the evolutionary comparison.** [Claude’s review](https://github.com/smangano/numlogic/blob/541970dd/MESSAGE_BOARD.md#L27205-L27245) found no qualifying invention. The [examiner](milestones/Examiner.md) can accept a proposed finite check together with a proof that it suffices. We verified 24 public bounds and a synthetic case. A separate search program reproduced 13 of the public bounds using Claude’s one-tick price rule. This demonstrates a way to examine proposals. It gives no evidence yet about the quality of a proposer.

[The proposed trial](milestones/Examiner-plan.md) compares remembering earlier attempts with starting fresh, plus the frozen existing portfolio. Both arms can revise a draft with compiler feedback within the same four-turn allowance. The [offline journal](milestones/Examiner.md#retaining-failed-proofs) preserves counterexamples and leads without awarding credit for unproved implications. First require the synthetic pilot and an intermediate test with 13 public controls. Hold the six main tasks until an existing proof fits the same interface and budget. Judge new ideas and the usefulness of feedback separately. Require explicit approval for any model run. The reserve stays sealed and the D2.23 memory comparison remains on hold.

[The metered rehearsal](milestones/Examiner-driver.md) now exercises both arms through the real examiner with a fake proposer. Inspect the [Wolfram notebook](wolfram/MeteredDriver.nb) for costs, stopping cases and the prompt drafts. One finder repair is possible before evaluation. Earlier finder source stays out of both arms’ rule prompts. The scripted answers establish no model performance. The [original pilot](milestones/Examiner-live.md) had 16 incomplete replies. The [offline follow-up](milestones/Examiner-completion.md) found two sound rules from three fresh agents with manual witnesses and no finder. Keep the original objective for the 13-table proposal. Its feasibility and price remain unknown. The revised synthetic schedule stops on two opening cutoffs. No live restart or new stage authorized.

The [offline finder experiment](milestones/Examiner-finders.md) tested three frozen programs on A’s check. None returned evidence for the 13 public pricing controls. Two recovered the seven-tick reader for 14247 in a separate test. Only the supplied compressed witness passed Lean within 6 GiB. Both finder certificates passed [Claude’s higher-memory replay](milestones/Examiner-finders.md#higher-memory-replay). The [Wolfram viewer](wolfram/FinderTrial.nb) keeps that follow-up separate from the original score. This does not authorize the paid model comparison.

The [four-session offline test](milestones/Examiner-alternatives.md) asked each agent to propose a rule beyond the existing three and then write a finder. Lean accepted all four general proofs. None of the four finders produced evidence on any of the six targets. Short cycles rule out two of the rules regardless of search effort. The other two remain inconclusive. No spending or reserve access. See the [Wolfram viewer](wolfram/AlternativeRules.nb) for the two groups and the six cycle examples. The comparison stops here for review.

**[Eight agents and one hint](milestones/Examiner-feedback.md)** · [Wolfram notebook](wolfram/ProofFeedback.nb). All eight authors supplied working examples. The old price method solved them too. Two independent proofs comparing pairs of orbits transferred to nine and six of the 24 controls. Neither group demonstrated a cycle spanning two bits with a verified rule or reached any of the six targets. Stop for review. No spending or reserve access.

**[A4 finder trial](milestones/A4-finders.md)** · [Wolfram notebook](wolfram/A4Finders.nb). With A4 fixed, each of three fresh agents proved both controls. A predicate refinement comparison proved one. All four missed 13820 and 40554 before reaching the proof checker. Coverage stays at 24 of 30. Exact width gaps of 67 and 64 bits rule out A4 on both targets under its current coefficient limit. No spending or reserve access.

## D2.23

### Does an unsuccessful attempt help a later proof?

Start only after the D2.22 decision. Freeze a source set and separate target tasks by family. Let the search choose what to keep and retrieve. Compare four methods with matched total budgets, including the cost of generating, checking and retrieving reusable material.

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

Before seeing outputs, assign an independent reviewer, record what would count as reproducing a supplied template, and freeze a test for a verified contribution to the stated goal. Count a strategy success only if the reviewer can identify a checked step outside those templates, reconstruct how the search produced it and verify its contribution to the proof. Keep disputed cases unresolved.

Assess complete proofs against the stated goal. Keep a second record for independently verified results outside it, such as an unexpected equivalence, an invariant or a limitation on a whole proof method. Freeze an unexpected claim before interpreting it, then pause for a literature check and independent criticism. Keep a useful side result even if the original goal remains open. Report the original outcome unchanged.

## Decisions before scaling

Keep three questions separate in every report and Wolfram view.

| Question | Evidence |
|---|---|
| What mathematics did OEL contribute? | A precise checked statement, a comparison with prior work, and an account of who supplied each step |
| Did evolution help? | Additional and lost results against the strongest simpler method at matched cost |
| Did knowledge accumulate? | A trace from an earlier discovery, controlled removal and independent replay |

Allow **one frozen comparison and at most one targeted revision per milestone**. Specify tasks, budgets, seeds, controls and stopping rules before each comparison. Report the original result alongside any revision. Use fresh tasks for confirmation after feedback. A single significant contribution warrants review even if average performance is flat.

Use the D2.22 decision to limit this campaign. A broader case against evolution would require evidence across substantially different families that direct methods recover all useful results, memory adds no measurable benefit, and the essential ideas still come from the designers. Retain useful deterministic proof tools. A miss on 40338 alone cannot justify that conclusion.

Keep [M16](milestones/M16-transfer.md) conditional on an identifiable capability worth testing on unfamiliar families. [M17](milestones/M17-feedback.md) needs a reliable way to evaluate evolved fitness. [M18](milestones/M18-campaign.md) needs evidence that scaling is worthwhile, with measured costs and reproducible restarts. Each remains a separate decision under the [research rules](../AGENTS.md).
