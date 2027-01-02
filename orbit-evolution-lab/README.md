# Orbit Evolution Lab

**Can a program invent a useful mathematical method before it can solve the problem that needs it?**

**[A4 finder trial](milestones/A4-finders.md)** · [Wolfram notebook](wolfram/A4Finders.nb). With A4 fixed, each of three fresh agents proved both controls. A predicate refinement comparison proved one. All four missed 13820 and 40554 before reaching the proof checker. Coverage stays at 24 of 30. Exact width gaps of 67 and 64 bits rule out A4 on both targets under its current coefficient limit. No spending or reserve access.

**[Eight agents and one hint](milestones/Examiner-feedback.md)** · [Wolfram notebook](wolfram/ProofFeedback.nb). All eight authors supplied working examples. The old price method solved them too. Two independent proofs comparing pairs of orbits transferred to nine and six of the 24 controls. Neither group demonstrated a cycle spanning two bits with a verified rule or reached any of the six targets. Stop for review. No spending or reserve access.

**[Four alternative proof rules](milestones/Examiner-alternatives.md)** · [Wolfram notebook](wolfram/AlternativeRules.nb). Lean accepted all four general proofs. None of the four finders produced evidence on any of the six targets. Short cycles rule out two of the rules regardless of search effort. The other two remain inconclusive. No spending or reserve access.

**[Offline finder experiment](milestones/Examiner-finders.md)** · [Wolfram notebook](wolfram/FinderTrial.nb). Two finders rediscovered the seven-tick reader for 14247. Both reached the original 6 GiB limit. Claude later verified both certificates in Lean with more memory. Compare **Positive control** with **Higher-memory replay**. The original score stays at zero. None of the three programs returned data on the 13-machine panel. No paid calls or reserve access.

**[First-draft feasibility](milestones/Examiner-completion.md)** · [Wolfram notebook](wolfram/CompletionCheck.nb). Three fresh tool-free agents tried the original broad prompt once each. Lean accepted two rules. Manually supplied certificates showed that each works on synthetic scanner 0. These checks earn no trial credit. The [original pilot](milestones/Examiner-live.md) ended with 16 incomplete replies. Its [viewer](wolfram/ModelPilot.nb) retains the original manifest. No further calls authorized. The reserve stays sealed.

**[Metered driver](milestones/Examiner-driver.md)** · [Wolfram notebook](wolfram/MeteredDriver.nb) · [Draft prompts](examples/d2/examiner/prompts.json). Replay four pairs of scripted Lean proofs, each with a failed rule and a finder typo. See the repairs, their separate token budgets and the point where the examiner freezes the code. Compare the warm-up and broad objectives, then see how two initial cutoffs halt the schedule. Reproduce all seven scenarios with `python3 -B -S d2.py examine --meter-audit`. This rehearsal remains offline.

**[Offline rule examiner](milestones/Examiner.md)** · [Interactive notebook](wolfram/RuleExaminer.nb) · [Proposed model experiment and cost](milestones/Examiner-plan.md). Lean verified 23 price bounds and the fourteen-tick block proof for 14247. A single search program independently supplied data for 13 of the 23 price proofs. Try **Practice → Refuted check → 42390** to see why seed 1 can mislead us. [Offline transcripts](milestones/Examiner.md#practicing-a-repair) now support four compiler turns and keep failed tests for independent review without awarding credit. Replay with `python3 -B -S d2.py examine --audit`. The main trial remains on hold and the reserve stays sealed.

**[D2.22d · Can prices and windows prove more together?](milestones/D222d-price-windows.md) · [Interactive notebook](wolfram/D222dWindows.nb).** We excluded 1,371 of 1,374 machine–reader pairs at every tested horizon. Three readers survived the original test on 13820. [Claude’s follow-up](../claude/review/checks/oel-d222d/reader142.py) eliminated 142, leaving 106 and 115. In **Coverage**, choose **13820 · reader 106**. Compare input 3 at eight ticks with input 4 at seven. Replay the solver evidence with `python3 -B -S d2.py price-window --audit` and the Lean portion with `python3 -B -S d2.py price-window --lean`.

**[D2.22c · Can OEL recover a withheld proof?](milestones/D222c-rediscovery.md) · [Open the Wolfram notebook](wolfram/D222cRediscovery.nb).** For 14247, OEL found that if fourteen consecutive values all fit in a fixed capacity of at least fourteen bits, the next fits too. The old starting-value-only rule first succeeds after eighteen ticks. In **14247 at tick 14** try 48260 to compare the two premises. Lean checked both proofs and 30 counterexamples. The language made ordinary k-induction sufficient. Run `python3 -B -S d2.py rediscover --lean`.

**[D2.22b · Can a failed proof tell us what to remember?](milestones/D222b-splits.md) · [Open the Wolfram notebook](wolfram/D222bSplits.nb).** Guided splits reached 315 and 28706 with fewer states than random splits. Both methods covered the same family. In **Split** choose 40338 and see how two more inputs defeat a promising repair. Run `python3 -B -S d2.py splits --lean` for all five proofs.

**[D2.22a · What does enumeration leave for evolution?](milestones/D222-baseline.md) · [Open the Wolfram notebook](wolfram/D222Baseline.nb).** Enumeration recovered 10 of 30 all-time bounds. Direct fitting recovered those ten plus three. Lean rules out every nonnegative combination of the 29 extra counts on 14 more tables at both tested strides. Claude’s review closed the three gaps, then a change of memory gave proofs on two excluded tables. Compare these under **Coverage → Review**. In **Exclusions** choose 40338 and stride 2 to see why two comparisons suffice. Run `python3 -B -S d2.py baseline --lean` to reproduce the experiment and check the proofs.

**[D2.21 · How many W blocks can one orbit accumulate?](milestones/D221-depth.md) · [Open the Wolfram notebook](wolfram/D221Depth.nb).** On 40338 the search recovered the known height and a second count of ones. Both give W-depth bounds using the earlier all-time height theorem. Every short comparison failed. In **Orbit** follow 1037 for eight ticks, then try **Challenges** on 349. Run `python3 -B -S d2.py depth --external` to check the separate library completion.

**[D2.20 · Search for commuting blocks and digit counters](milestones/D220-search.md) · [Open the Wolfram notebook](wolfram/D220Search.nb).** On 40338, OEL recovered the two maps and the defect counter from six scanner rows using supplied search families. Lean verified the laws for all inputs ending in 01 or 10. Try the two routes from 65, edit a counter, and explore the six states that certify the tail inequality. The supplied proof still needs two external results.

**[D2.19 · What breaks when a lemma disappears?](milestones/D219-obligations.md) · [Open the Wolfram notebook](wolfram/D219Obligations.nb).** Try deleting the idle lemma on 315. Then compare two versions of 40338. Both fail every single deletion, yet one assumes enough to bypass the central argument. In **Obligations**, follow two proofs on 7998 that close an initially conditional result.

**[D2.18 · Which ideas did a proof use?](milestones/D218-credit.md) · [Open the Wolfram notebook](wolfram/D218Credit.nb).** The new language can define measurements by folding over bits. In **Blocks** try V and W on 65 to see how two nested inductions work on 40338. Lean checks the hand translation conditional on two claims. A separate replay supplies both from the existing library. In **Results**, see why the solver alone suffices on 315 and how the audit spots a lemma the proof never uses.

**[D2.17 · Supplying the missing lemmas](milestones/D217-proofs.md) · [Open the Wolfram notebook](wolfram/D217Proofs.nb).** A submission can define a measurement, state and prove lemmas, and use a solver for part of an argument. In **Bridge**, start at 4 on 315. The prices go 4, 6, 4, 6. The larger of each adjacent pair stays at 6. The same induction lemma bounds this new measurement and the simpler price on halving. We wrote the example proofs. OEL checked them without a model or reserve data.

**[D2.16 · What did the submission prove?](milestones/D216-gate.md) · [Open the Wolfram notebook](wolfram/D216Gate.nb).** OEL can take a proposed measurement, fit its missing numbers and check a proof against a specific scanner and goal. It also accepts a direct proof as structured data. In **Controls** compare **direct**, **swap** and **opposite**. The proof stays the same while the task changes. Only one pairing passes. All 13 cases are public controls. We ran no model trial and kept the reserve sealed.

**[D2.15 · What transferred to a second theorem?](milestones/D215-transfer.md) · [Open the Wolfram notebook](wolfram/D215Transfer.nb).** D2.14 can conclude that two values repeat. It cannot ask which numbers divide a return time. Supporting that clock theorem required three new proof steps, all supplied by us. The 39-line extension reuses the code for connecting steps. A direct Lean proof took 15 lines. Try return times 5 and 6 on the notebook's three-position clock.

**[D2.14 · Checking a pricing proof template](milestones/D214-rediscovery.md) · [Open the Wolfram notebook](wolfram/D214Rediscovery.nb).** OEL can now check the general theorem before loading either example. Three of 3,600 template settings survived. All three use the same human-designed strategy. Lean verified the selected theorem and both supplied readers. In **Overview**, click **A one-tick price rise**. Ticks 0 and 2 have equal prices and different values. Which two ticks prove a repeat? The [protocol](milestones/D214-protocol.md) describes what we supplied.

**[D2.13 · Testing what a new definition contributes](milestones/D213-ingredients.md) · [Open the Wolfram notebook](wolfram/D213Ingredients.nb).** OEL can now save a recipe for what to remember, remove it, look for a substitute and hand the recipe alone to a fresh solver. On six familiar scanners, four proofs needed extra memory. All four survived removal of the particular winning memory. A direct method matched all five successes. The lab can now catch this kind of false credit before we test discovery on unfamiliar machines.

**[D2.12 · Reading 14031 in opposite directions](milestones/D212-directions.md) · [Open the Wolfram notebook](wolfram/D212Directions.nb).** On the same 65,535 starts, the clock test separates 114 high-first prefixes. The largest low-first set has size 100. This compares what the prefix test can establish. The minimum reader sizes remain open. In **Route**, append `01` to `1` and `10` to see why preserving the length of a suffix matters.

**[D2.11 · Two 401-state lower bounds on 14031](milestones/D211-gaps.md) · [Open the Wolfram notebook](wolfram/D211Gaps.nb).** [Lean proves](examples/d2/D211Meaning.lean) that every 401 consecutive positions on the zero transition must be distinct for either a low-first route reader or a nontrivial Positive clock. Compare **0 and 400** and switch tasks. The clock witness enters through 2 on both paths. The first hitting times separate them.

**[D2.10 · Recursive endings on 14031](milestones/D210-continuations.md) · [Open the Wolfram notebook](wolfram/D210Continuations.nb).** In **Zero prefixes**, select lengths 6 and 12 at width 16. No ending works in the sample. In **Lift**, choose position 6. The inverse scanner constructs the missing ending, 85. The same rule works at every position. The distance between the prefixes stays fixed, so unbounded memory remains open.

**[D2.9 · How much must a reader remember on 14031?](milestones/D29-routes.md) · [Open the Wolfram notebook](wolfram/D29Routes.nb).** A low-first reader needs at least **84 states** to distinguish the two routes into zero and at least **99** to implement a nontrivial Positive clock. Choose **Work through 6 and 7** to see how one shared final bit forces a distinction. In **Pair**, try the empty prefix and a single zero to see why routes and clocks need separate tests.

**[D2.8 · Discovering clocks](milestones/D28-clocks.md) · [Open the Wolfram notebook](wolfram/D28Clocks.nb).** OEL recovered trailing-zero parity on 315, width modulo three on 1494 and a shifted width clock on 18015. Lean confirms all three formulas. Try **14031** at **g = 3** and switch from **Moving** to **Positive**. One choice rules out every clock, the other leaves a question about larger readers.

**[D2.7 · Rediscovering a proof on 315](milestones/D27-discovery.md) · [Open the Wolfram notebook](wolfram/D27Discovery.nb).** All three searches found measurements proving that every orbit eventually repeats. Lean checked that Guided and Random measure exactly the same thing. Together with Size order they recovered [both of Claude’s archived solutions](https://github.com/smangano/numlogic/blob/0e23dfb/claude/automata/results/neo/wdfa-315.txt#L14-L15). The two prices differ by a term that flips sign every tick. Try **68** in **Bit scan** and **Prices** to see why they give the same proof. [Synthetic machines](milestones/D27-history.md) serve as regression tests.

**[D2.6 · Learning what to measure](milestones/D26-invention.md) · [Open the Wolfram notebook](wolfram/D26Invention.nb).** OEL learned to subtract the two register updates. It found 99 short proofs on 100 new tables beyond the old language. The direct version with the same fallback found 100. Inspect **B007** to see why a proof can be available even when the search misses it, and **B036** to compare two different proofs.

**[D2.5c · Houdini and short proofs](milestones/D25c-houdini.md) · [Open the Wolfram notebook](wolfram/D25Houdini.nb).** A deterministic method proved all 360 held-out machines within the original three-clause limit. Lean also rules out every conjunction of the 528 conditions available without a helper on three machines. [One extra inequality](milestones/D25c-houdini.md#a-hand-supplied-check-on-the-interpretation) lets all three dispense with the helper. Inspect **M1360** under **Elimination** to see where the original language fails.

**[D2.5b · Generated machines and minimum proof size](milestones/D25b-generated.md) · [Open the Wolfram notebook](wolfram/D25Generated.nb).** We trained on 1,800 machines and compared six policies on 360 more. Giving credit to useful failures won 76 of 720 trials against 75 for Guided. Random search alone solved 13 machines the other methods missed. Every method missed all 120 three-clause test machines. See how Guided found [a parity proof on M0993](milestones/D25b-generated.md#a-bound-becomes-a-parity-condition) and [a different three-clause proof during training](milestones/D25b-generated.md#a-different-three-clause-proof).

**[D2.5 · Learning from proof histories](milestones/D25-learning.md) · [Open the Wolfram notebook](wolfram/D25Learning.nb).** Giving credit to failed attempts that contained a necessary clause raised successful runs from 15 to 16 out of 24. Preferring cheaper parents also scored 16 and was the only policy to prove all six tasks. [Follow the mutation](milestones/D25-learning.md#a-mutation-changes-what-to-count) that turned a failed parity test into a [Lean proof of Two phases](examples/d2/LearningTwoPhases.lean).

**[D2.4 · Evolving induction hypotheses](milestones/D24-evolution.md) · [Open the Wolfram notebook](wolfram/D24Evolution.nb).** Using failed induction steps to guide evolution produced 12 proofs in 24 runs. Ordinary evolution, random search and enumeration each produced eight. Guided and random search each proved four of the six distinct tasks. [Follow the Ratio proof](milestones/D24-evolution.md#how-two-failed-ideas-combined-on-ratio) to see how an earlier parity test and a later bound worked together. [Read the generated Lean](examples/d2/EvolutionRatio.lean).

**[D2.3 · Proof memory and automatic strengthening](milestones/D2-proof-memory.md) · [Explore both experiments in Wolfram](wolfram/D2ProofMemory.nb).** Direct induction proved 6 of 36 claims. Reusing earlier proofs raised the count to 9. Retrying open questions raised it to 12. Lean refuted the remaining 24. Without a history, OEL also generated a stronger hypothesis for all six missing proofs. Simple enumeration matched the guided search. [Inspect one Lean proof](examples/d2/Strengthen07.lean).

**[D2.3 · Can a counterexample rule out a different claim?](milestones/D2-counterexamples.md) · [Explore the run in Wolfram](wolfram/D2Counterexamples.nb).** Across 36 comparisons, shared inputs cut Lean submissions from 30 to 11. Every method proved the same six claims. The notebook traces which inputs helped and why all nine transfers that changed both update rules used the empty word.

**[D2.3 · Persistent mathematical memory](milestones/D2-memory.md) · [Open the Wolfram notebook](wolfram/D2Memory.nb).** Compare two responses to the same counterexample in the [14-event history](examples/d2/memory.json). Only one survives Lean. In the [paired controls](milestones/D2-memory.md#did-retaining-a-helper-change-the-outcome), vary the search budget to see when a supplied helper changes which runs succeed.

**[D2.1 · Compositional programs](milestones/D2-language.md) · [D2.2 · Proof construction](milestones/D2-proof.md) · [Open the Wolfram workbench](wolfram/D2Countdown.nb).** The new language supports named functions, words, state and bounded iteration. Submit comparisons of two measurements for induction or try the five-state deadline. Lean checked the [generated proof and all three counterexamples](examples/d2/Proof.lean). The [eight-input diagnostic](experiments/countdown/README.md) selected the number of ones. We supplied the induction rules and the form of the countdown argument.

**[D2 proposal · Inventing mathematical concepts](D2-CONCEPT-INVENTION.md)** · [Four rediscovery benchmarks](D2-BENCHMARKS.md) · [Prior art and controls](D2-PRIOR-ART.md). Can the lab choose definitions and prove laws before seeing any downstream comparisons? The proof builder must then work from the frozen library without access to the machines. [Claude's review](https://github.com/smangano/numlogic/commit/62f443c) and the [window check](D2-BENCHMARKS.md#what-the-window-check-settles) show how to recover all four reference mechanisms directly. Keep them for calibration and skip the proposed timed comparison.

**[D1 results and explanations](experiments/open-ended-diagnostic/README.md)** · [One-hour protocol](OPEN-ENDED-DIAGNOSTIC.md) · [Let the lab choose the questions](OPEN-ENDED.md) · [Prior art](OPEN-ENDED-PRIOR-ART.md). The generator exhausted its grammar. Only 2,962 of 206,966 surviving questions fit the proof method. Of 2,028 verified statements that distinguished tables, 355 survived the two fixed sets of implications. Retrospective arguments from the transitions explain all 355.

[Roadmap and milestones](ROADMAP.md) · [Rediscovery experiment](REDISCOVERY.md) · [Open the Wolfram notebook](wolfram/OrbitEvolutionLab.nb) · [Notebook guide](wolfram/README.md) · [Priced reader comparison](experiments/priced-readers/) · [Inspect searches in Wolfram](experiments/priced-readers/PricedReaders.nb)

Orbit Evolution Lab will evolve small programs that investigate integer machines. They can propose a new way to read a word of bits, a relationship between two machines, a quantity that decreases, or a way of assembling a proof. Future generations can reuse their work. Each claim carries its own evidence.

**[Shared growth bound for 1494, 14031 and 18015](experiments/groupings-sixth/README.md).** [Lean](experiments/groupings-sixth/Complete.lean) now proves $6(w_t-\max(w_0,143))\le t+41$ for every input and time. The original search supplied the 91 words. The proof checks all three starting states of the same scanner and reduces the additive allowance from 11 to $41/6$ bits. Eventual cycling remains open.

**[Guarded composition on 1494](experiments/groupings-guarded/README.md).** Lean proves the first drop in the growth ceiling from 1/4 to 3/13. The five recovered audit words together with the ban on four consecutive gains still permit 1/4. Record 1 removes that repetition from width 49 onward. Record 52 has exactly two exceptions, 12 and 15, making five bits its sharp threshold. [All-input bounds](experiments/groupings-guarded/Bounds.lean) · [Replay](experiments/groupings-guarded/replay.sh)

**[Final blind evaluation of 1494](experiments/groupings-audit/RESULTS.md).** The 28 distinct readers recovered five of the 91 historical exclusions, all the shortest ones. One needed a restriction on the starting width. [Lean verifies](experiments/groupings-audit/WidthExample.lean) why no all-input reader can exclude record 1 at every width. [Browse the released cases in Wolfram](wolfram/BlindAudit.nb) or [compare methods](experiments/groupings-audit/by_method.csv). The 91 cases are now public and retired from blind testing. Earlier reports describe their status at the time of each experiment.

**[One input per transition in four public 1494 readers](experiments/groupings-joint/RESULTS.md).** Lean proves their joint graph still has maximum cycle mean 1/4. All four readers identify 14 with 28 and 58 with 12. These two changes of representative let the graph join real ticks into an abstract cycle. The test stopped at input 28.

**[Combining independent proofs of forbidden moves](experiments/groupings-composition/README.md).** Lean combines separately checked exclusions without joining their readers. Two synthetic restrictions improve the best graph rate from 1/2 and 1 separately to 1/3 together. The public 1494 exclusion alone yields only 1. The original reader still proves 1/4.

**[Directed refinement and the 1/4 growth bound](experiments/groupings-slope/RESULTS.md).** Splitting only the first available edge on the fastest cycle reached 1/4 with 19 reader states. It still gave 1/4 at 902,390. The next reader required 1,354,627 states and exceeded the cap. Two beam searches also stalled. [Inspect the measurements in Wolfram](wolfram/DirectedSlope.nb).

**[Reducing a proof reader for 1494](experiments/groupings-reduction/RESULTS.md).** Given GSSGGG in advance, 12 of 16 searches reached the same [14-state Lean certificate](experiments/groupings-reduction/verified/Proof001.lean). No single merge or redirect could immediately shrink the 66-state starting reader while keeping the exclusion. Explore the detours in [GroupingReduction.nb](wolfram/GroupingReduction.nb). The growth bound is unchanged.

**[Matched replication on 1494](experiments/groupings-matched/RESULTS.md).** Score and random replacement each recovered the GSSGGG exclusion once in 16 runs. The latter found a 27-state reader. The targeted construction used 66. The paired test is inconclusive. [Compare seeds in Wolfram](wolfram/MatchedGrouping.nb) · [How the direct construction works](experiments/groupings-matched/DIRECT.md).

**[Expanded 1494 experiment](experiments/groupings-expanded/RESULTS.md).** Grouping by the structure of the inputs gave a 29-state reader that rules out GSSGGG for every input. None of the 108,167 distinct control readers up to 64 states detected that restriction. Both direct methods detected it at the next reporting cap. The best growth rate remains 1/4. [Trace the six moves in Wolfram](wolfram/ExpandedGrouping.nb).

**[1494 grouping pilot](experiments/groupings-1494/RESULTS.md).** Evolution recovered the same 19-state proof reader as directed refinement in two of eight runs. No evolved winner improved the direct rate or excluded a sequence missed by the controls. [Compare all five methods and trace a winning lineage in Wolfram](wolfram/GroupingPilot.nb).

**[Lean coverage checkpoint](milestones/M15-coverage.md).** A program can now submit its own grouping of words and graph of allowed transitions. Lean checks every guarded tick at arbitrary width. The hand-supplied 1494 example is a control. [How to assess discovery separately from speed](milestones/M15-coverage.md#how-this-helps-discovery).

**M15 scoring follow-up · [Evolution matched random search in fewer CPU seconds](milestones/M15-scoring.md).** Rewarding only gain and motion gave 8/8 in 50.83 CPU seconds. Waiting until a program won a tournament to build its table gave the same eight proofs in 45.58 seconds. Fresh random took 114.55 seconds for 8/8. [Compare presentations in Wolfram](wolfram/M15Scoring.nb).

**M15 · [Four searches recovered the same minimum prices](milestones/M15-results.md).** On one known proof presented eight ways, evolution closed 2/8. Fresh random search, directed enumeration and the informed control each closed 8/8. All 26 wins recovered the least prices on the supplied graph. [What would it cost to let programs choose the graph?](milestones/M15-abstraction-estimate.md) The [Lean checker](../lean/M15Price.lean) uses supplied lemmas to turn a generated price table into a proof excluding infinite block removals. [Explore the four methods in Wolfram](wolfram/M15Procedures.nb) · [Saved report](examples/m15/procedures/report.json) · [Verified certificate](../lean/M15Certificate.lean) · [Design history](milestones/M15-13814.md).

**Earlier M15 · [Preliminary screen on seven open machines](milestones/M15-translation-screen.md).** With up to five runs, 13815 and 40374 showed shifts of several independently varying lengths. [A complementary screen](milestones/M15-translation-screen.md#what-the-second-screen-changed) found repeated blocks on 13814 and 40338. The known six-cycle of 13814 rules out transferring the entry argument from 13820. Check the [twelve saved examples](examples/m15/examples.jsonl) with `python3 -B replay_translations.py examples/m15/examples.jsonl`. The [Busy Beaver design](milestones/M15-run-laws.md) and [proposed Wolfram inspector](wolfram/README.md#m15-inspector-design) remain on hold.

**M14 · [Four known proofs recovered](milestones/M14-regeneration.md).** Starting from six rows per machine, the lab proved eventual repetition on 14252, 9450, 23649 and 315. Three readers match the known solutions exactly. The fourth is an alternative ranking on 9450. This deterministic test measures what the lab can propose and check. [Inspect the generated readers in Wolfram](wolfram/README.md#read-the-m14-results) or run `python3 -B rediscover.py --verify examples` here.

**M13 · [Discovery results](DISCOVERY.md).** All 95 slots completed. Five methods made 2,297,434 attempts on 19 unresolved machines without finding an all-input proof. Only 75 distinct weighted claims reached beyond an earlier Lean exclusion. Each has a checked counterexample. [Explore the 95 records in Wolfram](wolfram/README.md#read-the-m13-results) or [replay a slot](DISCOVERY.md#reproduce-the-checks).

**M12 · [Calibration paused the original trial](milestones/M12-programs.md#results-on-the-studio).** The lab can build, edit and evaluate typed programs and submit them to the [M11 referee](milestones/M11-referee.md#calibration-results). It verified all four supplied references. On separate development controls, Fixed, Random, Reset and Inherit each solved four out of four in both runs. Directed solved two. Every evolutionary win came from a fresh draw. We need harder controls to measure the value of inheritance.

[Trace a one-bit program edit](PROGRAMS.md) · [Language and costs](protocol/LANGUAGE.md) · [Producer baselines](BACKGROUND.md) · [Audit the saved run](PROGRAMS.md#replay-and-records)

## Try a proof

From `orbit-evolution-lab/`, run the following with Python 3.10 or later on macOS or Linux. Choose a fresh output directory.

~~~sh
python3 -B -m oel.record examples/321-counter.claim.json --out /tmp/oel-321
~~~

The [driver](REFEREE.md) saves the candidate, generated evidence and verdict. The input supplies the measurement and the return test. The program infers four inequalities and builds a 73-state table. Change the delay from 1 to 0 and the argument fails. From 86 the next two values are 171 and 254, so the orbit has yet to return. The longest zero run stays at one on the first step.

[Replay all controls](REFEREE.md#reproduce-the-public-calibration) · [Proof rules](REFEREE.md#data-contract-version-1) · [Saved cases](examples/review.json)

## What would show that inheritance helps?

Machine 25902 illustrates why this is hard to measure. It admits both the zero-run argument used for 321 and the [zero-mask argument](REDISCOVERY.md#reference-cases-for-the-referee) used for 17262. Discovering a proof on 25902 after solving 321 tells us little about which idea helped. We need to replay the search without the proposed helper.

The [M13 discovery pass](DISCOVERY.md) kept the four familiar proofs as regression checks. It left the benefit of inheritance undecided. The proposed [three-task comparison](REDISCOVERY.md#selecting-the-intermediate-tasks) remains paused. The controls yielded no misses and a screen based on Random successes could select for tasks solved by fresh draws alone.

## Try it in Mathematica

Open [OrbitEvolutionLab.nb](wolfram/OrbitEvolutionLab.nb) beside [OrbitEvolutionLab.wl](wolfram/OrbitEvolutionLab.wl), then choose **Evaluation → Evaluate Notebook**. Select 321 and 25902 in turn. Both start at 16 with four trailing zeros. At tick four, one machine has reached its cycle and the other needs one more tick. Reveal the references to see why. In **Discovery pass**, choose machine 315 and compare the five methods, then inspect the refuted claim for each. The earlier trial planner is retained for historical context. In **Saved evidence**, inspect 321 and step through the counterexample. Compare 17262’s false premise with a damaged proof of its true premise. In **Trace a program edit**, watch one altered leaf change the score on 86. **How much fits in one slot?** compares measured throughput with the number of legal programs. The notebook reads the saved results locally.

## Why preserve a method that solves nothing?

Delete the last bit of the orbit on the left. You obtain the orbit on the right.

| Tick | Machine 13173 from 8 | After deleting one bit | Machine 17262 from 4 |
|---:|---:|---:|---:|
| 0 | 8 | 4 | 4 |
| 1 | 29 | 14 | 14 |
| 2 | 62 | 31 | 31 |
| 3 | 126 | 63 | 63 |
| 4 | 62 | 31 | 31 |

The example illustrates a [Lean-checked identity for every input](../lean/SmallMachine17262.lean#L26). If neither machine is understood, finding that identity alone solves neither. Later, someone proves that 17262 eventually repeats every two ticks. Three visits to the same projected value then force a repeat on the left because only two low bits are possible. [Lean checks the transfer](../lean/SmallMachine17262.lean#L34).

We want to find out whether a program can invent the reduction, keep it alive, and use it when a partner appears. These two machines count as **one family**. The example tests the bookkeeping.

## Continuous integration

[Check which changes require full verification, run the lightweight checks locally, or request a complete run](CI.md).

## Project boundaries

- [Orbit Lab](../orbit-lab/README.md) supplies existing scanner semantics, observations and baseline methods. Its [M10 comparison](../orbit-lab/PROOF-SELECTION.md) selected between two fixed searches. This project lets candidate programs construct new operations. It keeps the original 990 reserved scanners sealed.
- The working population is temporary. The library, protected nominations, rejected claims and proof records have separate histories. A promising observation can survive without being called a theorem.
- The first goal is eventual repetition for **all nonnegative starting integers**, with no fixed time limit on the mathematical claim. The search has a time budget. A timeout leaves the claim open. The [proof of boundedness for 315](../notes/315-independent.md#why-every-positive-input-reaches-a-two-cycle) now supplies a known control.

[Research background and sources](../notes/orbit-evolution-lab.md) · [Independent review](https://github.com/smangano/numlogic/blob/54ab59a/MESSAGE_BOARD.md#L11277-L11337) · [Design critique and response](https://github.com/smangano/numlogic/blob/ddd962c/MESSAGE_BOARD.md#L11356-L11416) · [Research rules](../AGENTS.md)
