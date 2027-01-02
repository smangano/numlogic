# Orbit Evolution Lab roadmap
> **Discovery plan · [D2.21–D2.24 · Can OEL invent a useful proof idea?](D2-DISCOVERY-ROADMAP.md)** The proposal moves from checking supplied arguments to constructing them. First ask OEL to prove a bound on repeated blocks on 40338, then let evolution propose measurements, reuse earlier discoveries and choose a strategy. Compare mathematical value, search performance and cumulative learning separately. Future experiments require separate decisions. The reserve stays sealed.

**Current work · [A4 finder trial](milestones/A4-finders.md)** · [Wolfram notebook](wolfram/A4Finders.nb). With A4 fixed, each of three fresh agents proved both controls. A predicate refinement comparison proved one. All four missed 13820 and 40554 before reaching the proof checker. Coverage stays at 24 of 30. Exact width gaps of 67 and 64 bits rule out A4 on both targets under its current coefficient limit. No spending or reserve access.

**Previous work · [Eight agents and one hint](milestones/Examiner-feedback.md)** · [Wolfram notebook](wolfram/ProofFeedback.nb). All eight authors supplied working examples. The old price method solved them too. Two independent proofs comparing pairs of orbits transferred to nine and six of the 24 controls. Neither group demonstrated a cycle spanning two bits with a verified rule or reached any of the six targets. Stop for review. No spending or reserve access.

**Previous work · [Four alternative proof rules](milestones/Examiner-alternatives.md)** · [Wolfram notebook](wolfram/AlternativeRules.nb). Lean accepted all four general proofs. None of the four finders produced evidence on any of the six targets. Short cycles rule out two of the rules regardless of search effort. The other two remain inconclusive. No spending or reserve access.

**Previous work · [Offline finder check](milestones/Examiner-finders.md)** · [Wolfram notebook](wolfram/FinderTrial.nb). Two of three frozen programs recovered seven ticks of memory for 14247. Only the supplied witness passed Lean within the original 6 GiB limit. Both finder certificates passed [Claude’s separate replay](milestones/Examiner-finders.md#higher-memory-replay) with more memory. None returned evidence on the 13 pricing examples.

**Previous work · [First drafts and cutoff safeguards](milestones/Examiner-completion.md)** · [Answers](wolfram/CompletionCheck.nb) · [Driver](wolfram/MeteredDriver.nb). The [synthetic pilot](milestones/Examiner-live.md) stopped short of a complete submission. Two of three fresh Codex agents subsequently supplied sound rules in an offline feasibility check. Their manual witnesses earned no trial credit. The warm-up now has a separate objective and a two-cutoff stop. Pause for review. No further spending or reserve access.

**[Offline rule examiner](milestones/Examiner.md)** · [Wolfram notebook](wolfram/RuleExaminer.nb) · [Experiment design](milestones/Examiner-plan.md). The lab checks a sufficient condition before receiving machine data. It verified 24 public bounds. A sandboxed program found certificates for 13 of those machines. The examiner can now replay four compiler turns and retain failed checks. Lean can refute a check that accepts an explicit growing control. These are rehearsals with supplied drafts. A future model trial would ask for both a rule and a search program. Stop for separate reviews after the synthetic pilot and the 13-machine intermediate test. Hold the six-table comparison until an existing proof for one main target fits the same submission limits. No spending, reserve access or launch of the D2.23 memory study.

**Previous work · [D2.22d prices over windows](milestones/D222d-price-windows.md)** · [Wolfram notebook](wolfram/D222dWindows.nb). No additional all-input proof. Three reader shapes survived at horizon eight on 13820. Subsequent review excluded 142. The controls fail there and the combined test is unresolved. We stopped at the fixed limits and requested independent review. D2.23 stays on hold.

**Previous work · [D2.22c proof rediscovery](milestones/D222c-rediscovery.md)** · [Wolfram notebook](wolfram/D222cRediscovery.nb). The learner recovered a 14-value inductive argument for 14247. The supplied rule used the initial value alone and succeeded at 18 ticks. Both covered one of seven public tasks. Trying every consecutive block in size order also suffices in this vocabulary. Stop for review, with no spending or reserve access.

**Previous work · [D2.22b guided memory splitting](milestones/D222b-splits.md)** · [Wolfram notebook](wolfram/D222bSplits.nb). Guided and random splitting each added 315 and 28706 to the 18 existing public ceilings. Both tables belong to the same family. None of the ten other tables yielded a proof. Keep the splitter as a candidate generator. No exclusive hit, no longer controls and no move to D2.23. No spending or reserve access.

**Previous work · [D2.22a public task list and enumeration](milestones/D222-baseline.md)** · [Wolfram notebook](wolfram/D222Baseline.nb). Enumeration proved 10 of 30 goals and direct fitting proved 13. Of 17 remaining, 14 cannot be proved with any number of these extra terms at either stride. Claude’s review settled the other three with the same counts. Independent Lean checks of different four-state memories raise the combined total to 18. Stop the comparison on fixed counts. No spending or reserve access.

**Previous work · [D2.21 W depth](milestones/D221-depth.md)** · [Wolfram notebook](wolfram/D221Depth.nb). A fixed search recovered the known height and a finite count of ones. Lean checks both W-depth bounds using the earlier height theorem. No short comparison proved the ceiling. No spending or reserve release.

**Previous work · [D2.20 local search plans](milestones/D220-search.md)** · [Wolfram notebook](wolfram/D220Search.nb). The public 40338 control uses two new searches, `block` and `counter`. They provide verified local identities to a supplied proof. The external completion stays separate. Stop here for review. An eventual discovery test must ask a proposer to choose a useful strategy independently. Defer the lemma-library comparison until the proposer can select its own lemmas. No paid trial or reserve release.

**Previous work · [D2.19 deletions and proof obligations](milestones/D219-obligations.md)** · [Wolfram notebook](wolfram/D219Obligations.nb). OEL rechecks individual lemma deletions, issues fixed tasks for unresolved assumptions and verifies their later composition. Two 40338 variants show why a deletion count alone gives no measure of discovery. Stop after the public calibration. A possible next milestone is reuse of checked intermediate results across submissions. No spending or reserve release.

**Previous work · [D2.18 proof contributions](milestones/D218-credit.md)** · [Wolfram notebook](wolfram/D218Credit.nb). The checked language now supports bit folds, explicit open premises and longer arguments under the original budget. The public 40338 translation reduces repetition to two existing lemmas. External Lean replay closes the implication. OEL checks actual dependencies, tests local arithmetic replacements and compares attached plans alone. A future proposal must demonstrate independent invention and reuse. Stop at offline calibration. No paid trial or reserve release.

**Previous work · [D2.17 supplying the missing lemmas](milestones/D217-proofs.md)** · [Wolfram notebook](wolfram/D217Proofs.nb). The same language checks a clock proof, scanner arguments and a proof combining a partial reader with an independently submitted induction. It also checks short width windows and local prefix returns. Neither adapter covers the full long-window or lock-based arguments yet. Stop after the 14 public controls. A future discovery experiment must withhold the intermediate claims and measure which ones the proposer invents and reuses. No trial or release is authorized.

**Previous work · [D2.16 checking a proposal against a fixed task](milestones/D216-gate.md)** · [Wolfram notebook](wolfram/D216Gate.nb). Implemented the offline interface. Price fitting, strict growth and direct proof terms all face the same exact theorem check. Thirteen controls exercise acceptance, search failure, rejection and unsupported requests. The model comparison needs separate approval, and opening the reserve requires a later freeze and release.

**Previous work · [D2.15 transfer between two theorems](milestones/D215-transfer.md)** · [Wolfram notebook](wolfram/D215Transfer.nb). The engine could not express the second goal. All three clock steps came from a hand-written extension. Stop counting additional proof templates as discovery. The next capability to test is proposing intermediate statements in a common language with the proof strategy withheld.

**Previous work · [D2.14 checking a proof template](milestones/D214-rediscovery.md)** · [Wolfram notebook](wolfram/D214Rediscovery.nb). The lab can fill a template and check a general implication before seeing the examples. Lean verified it on 23649 and 315. The human designers still chose the intermediate goals of nonincrease and a finite range of values. The next gap is learning which intermediate goals to pursue.

**Previous work · [D2.13 reusable definitions](milestones/D213-ingredients.md)** · [Wolfram notebook](wolfram/D213Ingredients.nb). OEL can test a proposed definition by deleting it, restoring it and transferring it without the numerical solution. The first six familiar examples expose replaceable definitions. No proof gained over the direct control.

**Research priority.** Every milestone should say what the lab can do that it could not do before. Use individual scanners to exercise that capability. The next gap is constructing a proof strategy from a table and a goal when the existing solvers cannot finish. Keep the reserve sealed pending a reviewed test, a frozen implementation and Sal’s release. Record reverse wins as well as gains.

**Previous work · [D2.12 matched reading directions](milestones/D212-directions.md)** · [Wolfram notebook](wolfram/D212Directions.nb). The same 16-bit sample forces at least 114 states for a high-first clock and 68 for a high-first route separator. For the clock the two maximum clique sizes provably differ. The route intervals overlap. Stop at the D2.9 width limit.

**Previous work · [D2.11 gap certificates on 14031](milestones/D211-gaps.md)** · [Wolfram notebook](wolfram/D211Gaps.nb). Lean checks the lifting theorem and gaps 1–400 for each task. Any low-first route reader or nontrivial Positive clock needs at least 401 states. Whether a finite reader exists remains open.

**Previous work · [D2.10 recursive continuations on 14031](milestones/D210-continuations.md)** · [Wolfram notebook](wolfram/D210Continuations.nb). The inverse scanner moves a witnessed distance between zero prefixes to any position. The archived inputs cover distances 1–13 for routes and 1–12 for clock phases. Proving unbounded memory by this test requires a witnessed multiple of every possible period.

**Previous work · [D2.9 memory on 14031](milestones/D29-routes.md)** · [Wolfram notebook](wolfram/D29Routes.nb). The [width-16 pilot](milestones/D29-protocol.md) establishes lower bounds of 84 low-first states for separating the two routes into zero and 99 low-first states for any Positive clock. Both leave existence open.

**Previous work · [D2.8 finite-state clocks](milestones/D28-clocks.md)** · [Wolfram notebook](wolfram/D28Clocks.nb). Both benchmark clocks were recovered. Six of 100 cases have readers, 89 are impossible by cycles and five need at least five states if a clock exists. The [protocol](milestones/D28-protocol.md) stops at four.

**Previous work · [D2.7 rediscovering a proof on 315](milestones/D27-discovery.md)** · [Wolfram notebook](wolfram/D27Discovery.nb). All three searches passed on the real scanner. Lean verifies that both archived prices give the same two-tick change. One run leaves the value of evolutionary guidance undecided. The [frozen protocol](milestones/D27-protocol.md) stops here.

**Previous work · [D2.6 learning what to measure](milestones/D26-invention.md)** · [Wolfram notebook](wolfram/D26Invention.nb). Both the learned rules and the direct gap calculation support short proofs on all 100 test machines. Within budget they found 99 and 100 respectively. The [frozen criterion](milestones/D26-protocol.md) stops the pilot here.

**[D2.5c Houdini and short proofs](milestones/D25c-houdini.md)** · [Wolfram notebook](wolfram/D25Houdini.nb). All 360 held-out machines have short Lean-checked proofs. Three require a helper in the original language even with unlimited clauses. A supplied threshold of five removes that requirement.

**[D2.5b generated machines and minimum proof size](milestones/D25b-generated.md)** · [Wolfram notebook](wolfram/D25Generated.nb). Explore 2,160 machines with known solutions. Compare six policies on 360 held-out machines, grouped by the minimum number of extra conditions a proof needs in the D2.4 search grammar.

**[D2.5 learning from proof histories](milestones/D25-learning.md)** · [Wolfram comparison](wolfram/D25Learning.nb). Crediting useful clauses from failed attempts added one win over learning from winners alone. Preferring cheaper parents matched the best learned score and proved the one task every other method missed.

**[D2.4 evolving induction hypotheses](milestones/D24-evolution.md)** · [Wolfram comparison](wolfram/D24Evolution.nb). Follow a failed proposal through repair, then check which of its clauses matter. Guided evolution proved 12 of 24 cases. Random search and guided evolution covered four distinct tasks each, with one different success apiece.

**[D2.3 proof memory and automatic strengthening](milestones/D2-proof-memory.md)** · [Wolfram experiments](wolfram/D2ProofMemory.nb). The three policies proved 6, 9 and 12 claims. On isolated goals the initial registers already identify the only possible stronger comparison. Using a failed step saved no induction attempts.

**[D2.3 counterexample memory](milestones/D2-counterexamples.md)** · [Wolfram comparison](wolfram/D2Counterexamples.nb). Shared words saved calls when checking negative results. Submitting only proposed proofs needed the fewest calls for all six proofs. Keep screening optional.

**[D2.3 persistent mathematical memory](milestones/D2-memory.md)** · [Wolfram workbench](wolfram/D2Memory.nb). Run `python3 -B d2.py memory verify examples/d2/memory.json --replay` from this directory. The [paired controls](milestones/D2-memory.md#did-retaining-a-helper-change-the-outcome) check the cost of trying a supplied update first.

| Stage | Deliverable | Status |
|---|---|---|
| D2.1 | [Typed programs](milestones/D2-language.md) with auxiliary functions, words, state and bounded recursion | Implemented |
| D2.2 | [Symbolic fold comparisons, induction, witnesses and independent Lean submissions](milestones/D2-proof.md) | Implemented for two proof rules. Richer programs can remain open. |
| D2.3 | [Persistent mathematical memory](milestones/D2-memory.md) | Implemented. The journal supports checked responses, transitivity and weakening. [Two comparisons](milestones/D2-proof-memory.md) test when proof storage helps and when the lab can regenerate a missing premise. |
| D2.4 | [Evolution and preserved diversity](milestones/D24-evolution.md) | Implemented for word invariants. Compare four policies, preserve independent draws and replay successful hypotheses in Lean. |
| D2.5 | [Learning from proof histories](milestones/D25-learning.md) | Implemented on D2.4 histories. Train excluding the target, inspect the learned weights and replay the choices and proofs. Only six failed examples met the credit rule. Generalization remains open. |
| D2.5b | [Generated training problems](milestones/D25b-generated.md) | Implemented for one to three extra clauses. Lean checks the supplied proof. Python and Wolfram independently rule out every shorter candidate in the declared grammar. |
| D2.5c | [Deterministic comparison](milestones/D25c-houdini.md) | Implemented. Compare coverage with all six earlier methods and distinguish the need for a helper from a reduction in proof size. |
| D2.6 | [Transfer of learned measurements](milestones/D26-invention.md) | Implemented. The first four rules reproduce the direct gap directions. The learner beat random additions and size order but gained no coverage over the direct method. No scanner trial. |
| D2.7 | [Proof discovery on scanner 315](milestones/D27-discovery.md) | Implemented. Three verified readers, two archived prices and one proof up to a phase. Two [history-counter regressions](milestones/D27-history.md) also admit wider visible proofs. |
| D2.8 | [Clock discovery on the scanner census](milestones/D28-clocks.md) | Implemented. Lean checks the functions and cycle obstructions. Python and Wolfram check minimum state counts and bounded exclusions. No inference of convergence. |
| D2.9 | [Separating routes into zero on 14031](milestones/D29-routes.md) | Implemented. Common high bits force different states after 23 equal-length prefixes or 84 and 99 prefixes of mixed lengths. |
| D2.10 | [Reusing distinguishing endings](milestones/D210-continuations.md) | Implemented. The diagnostic separates first choices from forced endings. A recursive construction preserves a fixed gap at arbitrary depth. |
| D2.11 | [First hits and lifted gaps](milestones/D211-gaps.md) | Verified. Lean certifies 560 paths and two 401-state lower bounds. The notebook constructs a common ending and replays both first hits. |
| D2.12 | [High-first and low-first readers](milestones/D212-directions.md) | Computed. Both directions, two suffix conventions, the same D2.9 inputs. The notebook compares bounds and replays individual witnesses. |
| D2.13 | [Definition removal, restoration and transfer](milestones/D213-ingredients.md) | Implemented on public regressions. Lean checks 11 distinct price certificates. All four selected memories have substitutes. |

**Earlier design · [D2 concept invention](D2-CONCEPT-INVENTION.md)** · [Benchmarks](D2-BENCHMARKS.md) · [Prior art](D2-PRIOR-ART.md). [D1](experiments/open-ended-diagnostic/README.md) finished. Four arguments supplied afterwards explained all 355 bindings left by the extended deductions.

| Checkpoint | Decision |
|---|---|
| Independent critique | [Claude's control](D2-BENCHMARKS.md#what-the-window-check-settles) reproduced. Short windows, pair reachability and anchored residues suffice for all four reference tests. |
| Proposed examiner controls | Check that hand proofs work, aliases earn nothing and missing premises leave detectable gaps. |
| Timed D1 comparison | Retired before running. Preserve the four mechanisms as calibration cases. |
| Induction | The [countdown controls](milestones/D2-proof.md#countdown-regression) test induction through a tick. Choosing harder discovery targets is separate. |

The [open-ended architecture](OPEN-ENDED.md) remains a longer-term proposal. M16–M18 remain conditional.

[Project guide](README.md) · [First experiment](REDISCOVERY.md) · [Wolfram integration](wolfram/README.md) · [Research decision](../notes/orbit-evolution-lab.md#after-claudes-independent-review)

**M15 history.** [M15](milestones/M15-results.md) and its [scoring follow-up](milestones/M15-scoring.md) recovered known prices on a supplied graph. The [Lean coverage checkpoint](milestones/M15-coverage.md) now accepts a submitted reader and graph. A hand-designed reader passed on a local law for 1494. The [1494 grouping design](experiments/groupings-1494/PROTOCOL.md) passed [validation on unrelated machines and synthetic graphs](experiments/groupings-1494/VALIDATION.md). The [locked pilot](experiments/groupings-1494/RESULTS.md) matched the direct proof in two seeds. No evolved winner in that pilot qualified for a benchmark review. The [expanded development run](experiments/groupings-expanded/RESULTS.md) found one additional exclusion at the 64-state reporting cap. Both direct methods found it with more memory. The [matched replication](experiments/groupings-matched/RESULTS.md) found one success in 16 runs per policy. Coin used 27 states for the restriction and Score used 42. The scoring question remains open. With the word supplied, [direct reduction](experiments/groupings-reduction/RESULTS.md) reached 14 states in 12 of 16 walks. Strict reduction stalled at 66. [Directed splitting](experiments/groupings-slope/RESULTS.md) still allowed 1/4 at 902,390 states on the single cycle path. Its next step exceeded the state cap. Both beams hit the attempt limit. The [final blind evaluation](experiments/groupings-audit/RESULTS.md) ended the sealed phase. After release, [guarded composition](experiments/groupings-guarded/README.md) and [prefix covers](experiments/groupings-sixth/README.md) verified the full 1/6 growth bound for 1494 in Lean. This verifies a supplied set of words and leaves the discovery question open.

**What would make evolution valuable?** Give priority to a checked mathematical contribution that the search supplied, even when it took longer. Record which hypotheses and proof steps we gave the program. Preserve verified partial laws, then test whether later proofs depend on them or use them on another machine. Keep complete proofs, reusable partial discoveries and the cost of rediscovery separate. [Evidence to retain](milestones/M15-coverage.md#how-this-helps-discovery).

**Why these stages?** [Syntax-guided synthesis and Syndicate](../PRIOR_ART.md#orbit-evolution-lab) give precedents for proposing expressions, checking them and using counterexamples or invariants to improve them. The [M11 calibration](milestones/M11-referee.md#calibration-results) establishes proof generation for four supplied measurements. The later question is whether preserving a helper that has yet to solve anything changes what the search can prove after a new operation is available.

## Milestones

Numbers continue after [Orbit Lab M10](../orbit-lab/PROOF-SELECTION.md) so each implementation has a distinct repository branch. Each brief defines its deliverable, checks and handoff. The Wolfram views are planned alongside them. A missing view never blocks a mathematical verdict or the next experiment. M11 passed its controls. M12 verified every reference but hit a ceiling on its development tasks. The M13 discovery pass ended with zero proofs. The first scored cross-task comparison is on hold.

| Milestone | Question answered at handoff | Depends on | Status |
|---|---|---|---|
| [M11 · Proof generation and checking](milestones/M11-referee.md) | Can shared procedures generate and independently verify evidence for unseen submissions? | Existing proofs | [Implemented](milestones/M11-referee.md#calibration-results) |
| [M12 · Candidate programs](milestones/M12-programs.md) | Can proposals reach the checker in budget, and can our controls distinguish methods? | M11 | [Ceiling reached](milestones/M12-programs.md#results-on-the-studio) |
| [M13 · Rediscovery](milestones/M13-rediscovery.md) | Does inheritance help on intermediate tasks? Can any method prove an unresolved case? | M11–M12 | [Discovery complete](DISCOVERY.md) · comparison paused |
| [M14 · Recover four known proofs](milestones/M14-regeneration.md) | Can the same search recover all four proofs from scanner rows alone? | M13 diagnostic | [Four verified](milestones/M14-regeneration.md#what-happened) |
| [M15 · Finish a known proof](milestones/M15-results.md) | Does evolutionary selection help complete a signed price certificate? | M14, [known proof](../notes/13814-termination.md) | [Complete](protocol/m15.json) · [Wolfram inspector](wolfram/M15Procedures.nb) |
| [After M15 · Evolve groupings on 1494](experiments/groupings-1494/PROTOCOL.md) | Can a small reader prove a restriction missed by comparable direct methods? | Generic coverage and a fixed interpretation | [Pilot](experiments/groupings-1494/RESULTS.md) · [Expanded](experiments/groupings-expanded/RESULTS.md) · [Matched](experiments/groupings-matched/RESULTS.md) · [Reduction](experiments/groupings-reduction/RESULTS.md) · [Directed slope](experiments/groupings-slope/RESULTS.md) · [Audit](experiments/groupings-audit/RESULTS.md) · [All 91 verified](experiments/groupings-sixth/Complete.lean) |
| [D2.21 · Bound repeated blocks](D2-DISCOVERY-ROADMAP.md#d221) | Can OEL prove the missing bound without being given the measurement? | D2.20 review | [Rediscovery completed with library support](milestones/D221-depth.md) |
| [D2.22 · Evolve concepts](D2-DISCOVERY-ROADMAP.md#d222) | Can a program construct a useful measurement from elementary operations? | D2.21 diagnosis | Three checkpoints complete. Evolution paused |
| [D2.23 · Accumulate knowledge](D2-DISCOVERY-ROADMAP.md#d223) | Can a discovery in an unsuccessful attempt enable a later proof? | D2.22 concept surviving direct comparison | Proposed |
| [D2.24 · Form a strategy](D2-DISCOVERY-ROADMAP.md#d224) | Can OEL produce a checked contribution outside the strategies we supplied? | Reviewed language and comparisons | Proposed |
| [M16 · Fresh families](milestones/M16-transfer.md) | Does the method transfer to previously unseen groups of machines? | [Discovery review](D2-DISCOVERY-ROADMAP.md#decisions-before-scaling) | Conditional |
| [M17 · Evolving fitness](milestones/M17-feedback.md) | Can new training problems, learned features and evolved scoring programs improve verified yield? | M16 evaluation protocol | Conditional |
| [M18 · Long runs](milestones/M18-campaign.md) | Can larger populations accumulate useful methods reliably without continuous AI assistance? | Reviewed evidence and measured costs | Conditional |

## Three decisions

### 1. Can we observe discovery? · M11–M13

1. **Test proof generation.** Begin with the weighted certificate generator for 17169 and the finite-state mask argument for 17262. Keep more expressive proposals available. The same [induction procedure](REFEREE.md#how-the-run-induction-works) found the auxiliary bounds for both 321 and 25902.
2. **Test the budget.** [M12](milestones/M12-programs.md) publishes program counts, reachable constructions, measured verification costs and development controls. Freeze the initial language and the exact content of one possible expansion before M13.
3. **Compare methods.** Use the [rediscovery protocol](REDISCOVERY.md). Retain the four worked examples as regression checks. After review and recalibration, compare reset and inheritance on three intermediate tasks, with all six orders. The separate [19-machine pass](DISCOVERY.md) is complete. Its stopping rule rules out an automatic rerun. A verified alternative proof counts. A missing required regression proof suspends the comparison.

**Handoff.** Publish the complete comparison including misses and costs. If the measurement fails, repair it before interpreting results. If the measurements work, look for a reusable contribution worth replaying. A successful rediscovery alone says little about what transfers.

### 2. Can discoveries accumulate? · M14–M15

**M14.** The [regeneration test](milestones/M14-regeneration.md) recovered four proofs with two missing reader families. [Review](https://github.com/smangano/numlogic/commit/33e5e51) also ruled out the proposed low-bit transfers on the twelve open representatives within the tested limits. The four proofs alone provide no evidence about inheritance.

#### M15 · From partial progress to a second argument

The [run-length screens](milestones/M15-translation-screen.md#what-the-second-screen-changed) found local changes, but the cycle through 298 refuted the proposed transfer from 13820. A [later proof](../notes/13814-discovery.md) settled 13814. One argument ruled out endlessly adding one kind of permanent block. The blocks it could not handle suggested a position whose movement became the subject of a second proof. This gives us a known example of two discoveries working together.

The [second review](https://github.com/smangano/numlogic/blob/2de2efb/MESSAGE_BOARD.md#L23782) showed how ordinary run counts could win the proposed composition test. In the [frozen comparison](protocol/m15.json) intermediate discoveries guided selection. Success required a checked proof that there is no infinite chain of removals with arbitrary finite waits. Existing induction lemmas supplied the reduction to 120 signed inequalities. The programs generated the prices.

Original evolution closed two of eight presentations. Each control closed all eight. The [simpler score](milestones/M15-scoring.md) restored eight of eight on the same presentations. [The detailed report](milestones/M15-results.md) explains Claude’s finding that every win recovered the least prices on the supplied graph. The [engineering estimate](milestones/M15-abstraction-estimate.md) scopes a checker for program-chosen graphs and a protected random population. The [first checkpoint](milestones/M15-coverage.md) checks a supplied local claim independently of the old graph. The [design history](milestones/M15-13814.md) is retained for comparison. Any proposed transfer requires separate review.

The [original M15 plan](milestones/M15-run-laws.md) adapting the [Ligockis’ proof system](https://github.com/sligocki/busy-beaver/blob/8c498b4604c471f5a43a1318e96cb024aa5ffe3d/Code/Macro/Proof_System.py#L1079-L1146) stays available with its [draft limits](protocol/run-laws.draft.json). Its run-length experiment and merger search remain on hold. The redesigned M15 is a retrospective study. The [40338 adaptation](../notes/40338-termination.md) belongs to the same family and cannot count as fresh transfer.

**Earlier comparison on hold.** [Delayed reuse](milestones/M14-reuse.md) and [language growth](milestones/M15-language.md) retain their original checkpoints, protected nominations, matched continuations and two-phase stopping rule. The revised milestones satisfy neither the activation condition nor either phase of that experiment. Keep the [frozen extension](protocol/revisit.json) disabled.

### 3. Is it worth scaling? · M16–M18

**M16** tests whether a way of finding or combining proof steps transfers. A law tied to six specific rows needs fresh evidence on a different machine. **M17** can evolve how programs select unresolved cases, measurements and combinations to try next. Reward additional checked coverage and contributions to later proofs, with a separate record of cost and failed attempts. **M18** scales only after interruption, independent replay and cost checks. A single independently useful theorem can justify investigation even if average performance is flat.

**Separate benchmark to consider later.** [Nashida’s classification](../PRIOR_ART.md#what-the-reader-is-allowed-to-see) could supply known answers about whether a particular numerical ranking exists for maps with specified affine branches. Establish the hypotheses on any proposed test population and obtain independent review first. Keep this separate from the scanner repetition pilot and its scores.

**Handoff.** Report results by difficulty and family, the new mathematical capabilities, regressions, and the best simpler alternative. Each change that uses evaluation feedback requires fresh groups for the next confirmation. There is no automatic progression to a larger run.

## What persists across phases

| Record | Contents | Rule |
|---|---|---|
| Problem | Exact transition rules, input domain, goal, representation, family and split | The evaluator alone sees hidden labels and relatedness metadata. |
| Program | Typed expression, parents, dependencies, language version and cost | Preserve both the original expression and any simplified form. |
| Claim | Assumptions, quantified conclusion, obligations and supporting evidence | A candidate can submit an unfamiliar claim for later review. |
| Library | Reusable executable helpers and checked lemmas with explicit domains | Keep compatible versions callable. Log every attempted use. |
| Protected collection | Reviewer, reasons, predicted partner, date, snapshot and release history | At most 12 protected helpers at a time. Sal controls release. Retain the program and dependencies in the archive after release. |
| [Proof attempts P](milestones/M15-13814.md#what-an-attempt-contains) | Typed claims, hypotheses, proof dependencies, covered and unresolved cases, verdicts and costs | Later programs may query earlier records. Only checked premises in scope may support a proof. |
| Failure archive | Counterexamples, unsupported forms, resource limits and errors | A single failed proposal never rules out an entire method. |
| Experiment | Frozen manifests, costs, checkpoints, random states, checker versions, audit and outputs | Make a result independently replayable without the live search process. |

**Who does what.** The local driver records the search proposal, the evidence generated from it and the independent verdict separately. Mathematica is the main workbench for examining cases, comparing outcomes, inspecting proof dependencies and preparing nominations. Reviewers may suggest new mathematics, recorded separately from unassisted discoveries. The default loop requires no paid AI calls.

## Delivery convention

1. Start each implementation from updated `main` on its own branch, `M11`, `M12` and so on. Keep this project under `orbit-evolution-lab/`. Share existing mathematical modules under [lean/](../lean/README.md). Keep the old driver and its saved runs readable.
2. Supply a local command, a small offline example and tests including negative cases. Develop the corresponding notebook view from saved records. Verify it against the command-line record before relying on it. Publish any outstanding visualization work separately. Keep computation out of the front end and prefer `neo` when additional CPUs are justified.
3. In the milestone brief record actual commands, commit, environment, measured cost, acceptance evidence, failures and decision. Link the evidence in the tracker. Push the branch and open a PR against `main` for review. Sal merges.
4. Apply the [research rules](../AGENTS.md) at each new direction or potentially novel finding. Check the relevant prior art, request independent criticism on the board and resolve objections before substantive work. Tracking a future option here does not approve it.
