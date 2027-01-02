# Orbit Evolution Lab in Mathematica

[Project](../README.md) · [Rediscovery protocol and sources](../REDISCOVERY.md#reference-cases-for-the-referee) · [Roadmap](../ROADMAP.md)

## Available now

Open [A4Finders.nb](A4Finders.nb) and choose **Evaluation → Evaluate Notebook**. In **Exclusion**, move the tick slider to see how the two long inputs exceed A4’s coefficient limit. In **Paired orbits**, choose 13820, six low ones and **Load small example**. The two inputs differ by dropping one low bit. Compare the widths at tick six, then change the pair count. **Original finder** shows the sixteen earlier traces. Choose a program and machine under **Evidence** to examine its logs, digit edges and simulation rows. **Fixed rule** displays the exact Lean source as text. The viewer checks the local archive and runs no external code. See the [report](../milestones/A4-finders.md). Run `WolframKernel -noinit -noprompt -script A4FindersTest.wls` in this folder to test the interface.

Open [ProofFeedback.nb](ProofFeedback.nb) and choose **Evaluation → Evaluate Notebook**. **Comparison** shows what changed when four of the eight sessions received an extra paragraph about failed proofs. In **Examples**, select an agent and change the starting value to see the bit width over twelve ticks. **Cycles** separates a demonstrated example from an exclusion or an unresolved question. In **Obstructions**, select **40338** to see how two methods fail on the four-cycle. **Targets** and **Controls** show the public tests. **Families** groups the verified controls by state permutation. **Drafts** displays saved prompts, Lean source and diagnostics as text. The notebook checks the local archive and simulates orbits locally. See the [report and replay instructions](../milestones/Examiner-feedback.md). Test with `WolframKernel -noinit -noprompt -script ProofFeedbackTest.wls` from this directory.

Open [AlternativeRules.nb](AlternativeRules.nb) and choose **Evaluation → Evaluate Notebook**. **Results** compares the four sessions on the six targets. **Methods** explains the proposed rules and **Controls** compares them on 24 previously covered machines. Choose **Machine** for the last stage, size of the returned data and diagnostics. Select 40338 to see why a four-step cycle rules out two entire methods. **Drafts** shows the check, proof and original submission as inert text. The viewer verifies its local files before displaying them. See the [report and replay instructions](../milestones/Examiner-alternatives.md). Run `WolframKernel -noinit -noprompt -script AlternativeRulesTest.wls` here to test it.

Open [FinderTrial.nb](FinderTrial.nb) and choose **Evaluation → Evaluate Notebook**. The **Original panel** tab shows the 13 machines by finder. A miss means the program returned `none`. A search limit means it was interrupted. **Positive control** compares each original 14247 result with Claude’s compressed witness. **Higher-memory replay** displays the later Linux checks from [Claude’s log](../../claude/review/checks/oel-finders/results.txt). The two verified certificates leave the original score unchanged. **Saved text** displays the prompt and three submissions. The viewer runs no Lean code. See the [experiment and replay instructions](../milestones/Examiner-finders.md). Run `WolframKernel -noinit -noprompt -script FinderTrialTest.wls` from this folder to test the viewer.

Open [CompletionCheck.nb](CompletionCheck.nb) and choose **Evaluation → Evaluate Notebook**. Switch between **Check** and **Proof** for A, B and C. The viewer displays the [offline answers](../milestones/Examiner-completion.md), manual witnesses and first rejection without executing Lean. Run `WolframKernel -noinit -noprompt -script CompletionCheckTest.wls` in this folder to check it.

For the archived pilot, open [ModelPilot.nb](ModelPilot.nb) and choose **Evaluation → Evaluate Notebook**. Start with **Rehearsal**. Select **Pair detail → 2** to see how the retry and feedback order changes. Compare draft acceptance with proof credit under **Repair rates**. In **Manifest**, switch the assumed output rate from 72 to 20 tokens per second. Compare a full first draft with a repair after a short 500-token draft. The 900-second timeout limits individual socket waits. A request can take longer overall and has zero automatic retries. **Local report** reads only an optional [sanitized export](../milestones/Examiner-live.md#separate-authorization-and-private-state). HTTP status and filtered error identifiers stay private. The [viewer](ModelPilot.wl) has no key, network client or launch control. Run `WolframKernel -noinit -noprompt -script ModelPilotTest.wls` in this folder for the kernel checks.

Open [MeteredDriver.nb](MeteredDriver.nb) and choose **Evaluation → Evaluate Notebook**. Compare **Call ledger → Cut off**, **Both cut off** and **Missing usage**, then **Paired attempts → pair 2**. Click either finder turn to see the charge and the remaining allowance. In **Prompt review**, compare the narrow warm-up with the broad objective. The [viewer](MeteredDriver.wl) reads the three local JSON files described in the [driver guide](../milestones/Examiner-driver.md). It has no network or spending controls. Run `WolframKernel -noinit -noprompt -script MeteredDriverTest.wls` in this folder to check it.

Open [RuleExaminer.nb](RuleExaminer.nb) and choose **Evaluation → Evaluate Notebook**. The viewer reads the [saved calibration](../examples/d2/examiner/report.json) and the linked public reader archives, including [Exact.lean](../../claude/review/checks/oel-d222b/Exact.lean). Keep the full checkout together. Keep [RuleExaminer.wl](RuleExaminer.wl) beside the notebook. It executes no proposal or model.

1. In **Practice** choose **Repair**, compare turns 1 and 2 and expand the submitted Lean terms. Then choose **Refuted check → 42390**. The check sees a fixed point at 1. The orbit from 2 grows without bound. Compare **Retained lead** to see what survives the two controls with zero proof credit. This viewer uses [three pinned rehearsals](../milestones/Examiner.md#practicing-a-repair) with illustrative token counts.
2. In **Coverage** choose 315 and click **Proved**, then **Follow an orbit**. On input 7 the values 7, 8, 12 have prices 8, 6, 8. Move forward one tick to see 6, 8, 6.
3. In **Orbit examples** choose **Width block** for 14247. In **Price window** select the synthetic 27736 and compare inputs 3 and 0. Each needs a different earlier price. Switch to 13820 to inspect an open fit.
4. In **Search** choose **11502 → First input 0 → Lower by one**. Changing the stored 4 to 3 makes the comparison 5 ≤ 4 fail. **Remove entry** removes a required credit. Click **Saved** to restore it. Explore all 27 positions and 13 machines. Edits run local comparisons without changing the verified file or rerunning Lean.
5. In **Rejections** compare the changed conclusion with the corrupt certificate. Only the latter gets as far as testing a concrete machine. In **Cost plan** choose **Pilot**, **Intermediate** or **Full plan** to compare cumulative costs. Move **Finder turns** from one to two to see the four-pair ceiling change from $3.14 to $3.59 with all four rule turns allowed. The two stages have separate output allowances. Changing the numbers cannot launch anything.
6. [How the examiner works](../milestones/Examiner.md) · [Proposed budget](../milestones/Examiner-plan.md). Run `WolframKernel -noinit -noprompt -script RuleExaminerTest.wls` in this folder to check the viewer.

Open [D222dWindows.nb](D222dWindows.nb) and choose **Evaluation → Evaluate Notebook**. Explore [the combined pricing and window test](../milestones/D222d-price-windows.md) on six public machines. The viewer checks the local [report](../examples/d2/d222d/report.json) and recalculates the displayed orbits. Reader IDs, sample IDs, states and ticks start at zero.

1. In **Coverage**, select **13814**, then **Width witness**. The window spans eight ticks. Click **Start**, then **›**. Tick 1 costs 30 bits. Tick 9 costs 31. Direct return fails, but the previous eight values already include one that needs 31 bits. Click **First failure** to see both tests fail at the window beginning at tick 23. The bottom table links to the first observed failures across all eight horizons on that same input.
2. Click **Four samples** to open **Certificate** on reader 5 of 13814. At tick 0 of sample 0, compare 34 with the end of sample 1 at 196521. Count how often the reader uses each transition. Both stop in state zero, so the end fees cancel. Move the initial tick or select another sample to inspect the other comparisons.
3. In **Prices**, try **Costly ones** and **State charges** or edit the individual charges and end fees. **Automatic** picks a saved example that exceeds the first eight prices when one exists. The menu limits apply only to the demonstration. Go to **Window** to vary the horizon from one through eight. **Your input** accepts decimal digits for a nonnegative integer below 2^256.
4. Click **Read peak** or **Read next value** to follow the reader from the lowest bit through the final fee. Change the reader to see how its memory changes which charges apply. For a solver exclusion, **Certificate** shows which of the eight inequalities your current charges satisfy on a selected sample.
5. Return to **Coverage** and select **13820 · reader 106**. In **Certificate**, click **3** under horizon 8 in the Starting price row. At tick 8 the saved price reaches 50, above 14 at the start but within the peak of 80. Click **Certificate** again and compare **4** under horizon 7 in the Maximum price row. Only the horizon-eight combined rule on readers 106, 115 and 142 remains unresolved. **Saved fit** in Prices restores the finite candidate.

Keep [D222dWindows.wl](D222dWindows.wl), D222Baseline.wl and its dependencies beside the notebook. Run `WolframKernel -noinit -noprompt -script D222dWindowsTest.wls` here for the local regression checks. The notebook does not invoke a solver, Lean or a model.

Open [D222cRediscovery.nb](D222cRediscovery.nb) and choose **Evaluation → Evaluate Notebook**. Follow the [proof rediscovery experiment](../milestones/D222c-protocol.md) from proposed tests to counterexamples and a bound for 14247. The notebook reads the [public report](../examples/d2/d222c/report.json) offline.

1. Click **14247 at tick 14**. The input 48260 fits in 16 bits. The value 245245 at tick 14 needs 18. This refutes the direct return rule at that horizon.
2. Choose **Same input with the learned rule**. This rule requires the first 14 values to fit together. Already at tick 1 the width is 17, so the rule makes no promise at 16 bits. In **Orbit**, choose **Block**. Now the capacity is 21, enough for the entire initial block. Move the marker to see the tests slide forward at this fixed capacity.
3. In **Proposals**, compare check 81 under Learner 222 and Learner 223. The former allows an extra bit at offset 2. Click **Replay failure** to compare widths before and after the shift. Both orders reach the same 14 tests at check 85.
4. In **Deletion**, remove any one of the 13 optional tests in the learned rule. The counterexample satisfies the remaining tests at the start and fails one tick later. Switch to **Direct**. Its first return uses 18 ticks. Each of offsets 14 through 17 can be removed individually from its associated block at the 18-bit floor.
5. In **Comparison**, choose another machine. The state limit of 131,072 interrupted all six other tasks. Their traces end at the last completed check, which can be shallower than the attempted depth.

Keep [D222cRediscovery.wl](D222cRediscovery.wl), D222Baseline.wl and its dependencies beside the notebook. Run `WolframKernel -noinit -noprompt -script D222cRediscoveryTest.wls` here to check the two notebook inputs, five panels, 21 runs and all recorded failure examples. The viewer checks the report hash and recomputes individual trajectories. Universal proofs require the separate all-input checks.

Open [D222bSplits.nb](D222bSplits.nb) and choose **Evaluation → Evaluate Notebook**. Explore the [saved memory searches](../examples/d2/d222b/report.json) for the 12 public tasks remaining after D2.22a and its review. The viewer checks the file hash and replays the arithmetic offline.

1. In **Comparison**, click **28706**. **Runs** shows three successful prices. Size order uses five states, Guided uses seven and Random uses fifteen. Click **Follow** to see the selected price along an orbit, then move the marker to inspect its digit charges and final fee.
2. In **By size**, switch between the four searches. The Tables column counts completed readers. The other columns count checks at individual strides. A reader can face two checks.
3. In **Split**, select **40338**. The comparisons 7 → 13 and 10 → 14 rule out the old reader at stride two. State 2 splits into two copies with opposite changes in stopping counts. Click an input to open **Trace split**, then try 1 → 5 and 13 → 21. Adding these two comparisons cancels all stop changes on the new reader. The four images together gain four bits and lose no visits to any digit in any state. This rules out the new reader at stride two as well.
4. Switch to **315**. The comparison starting at 4 has weight two. The other two have weight one. The largest decrease in a count is two, giving a drop of 2/4 per unit of weight. This guides the search. An all-input check still has to establish the price.

Keep [D222bSplits.wl](D222bSplits.wl), D222Baseline.wl and its dependencies beside the notebook. Run `WolframKernel -noinit -noprompt -script D222bSplitsTest.wls` here to test both notebook cells, all six panels, twelve splits and five prices. The illustration for each machine is a selected split from the guided search. It need not be an ancestor of a successful price. No solver or model runs in Mathematica.

Open [D222Baseline.nb](D222Baseline.nb) and choose **Evaluation → Evaluate Notebook**. Compare size-ordered enumeration with two direct ways of proving a ceiling for every future tick. The [public task list](../examples/d2/d222/tasks.json) was frozen before the [baseline run](../examples/d2/d222/report.json). The notebook reads those files offline. Only the optional GitHub links need a connection.

1. In **Coverage**, compare 2,048 attempts with 20,480. The larger budget continues the same order. Choose **Bound** to restrict the comparison to the five actual missing bound premises. **Gaps** shows the three tasks left undecided by the frozen run. **Review** shows the later results separately.
2. In **Task**, choose 321. Click a source link to inspect the original proof, or follow the links to other members of this family. The enumeration found a rule at proposal 228. Sample rejects count failed comparisons on small inputs. Product checks count proposals that reached the all-input test.
3. In **Orbit**, start 321 at 1 with **Enumeration**. The price alternates between 2 and 3. Look two ticks apart. Each initial price gives a ceiling for its own tick parity. Switch to **Scanner** to see a price that stays at 2 here. **Width only** displays the observed widths without claiming a proof.
4. Choose **Read this value** at tick 1. The enumerated price of 2 is its width plus one for the low zero. The previous digit starts at zero. **Read bits** computes the price from both the written formula and the compiled reader. With **Width only** it shows the actual scanner, including the dropped output and two flush bits.
5. In **Exclusions**, select 40338 and stride 2. The two rows give 10 → 14 and 14 → 46. Together they gain two digits and lose nothing on any of the 29 additional counts. Change **Count** to inspect the individual changes. The viewer checks every saved weighted sum using integer arithmetic. These exclusions concern this price language and the selected stride.

6. Choose **Coverage → Review**. Inspect the two prices on 14235 using **Review formula** and **Four states** in **Orbit**. On 10134 the four-state proof succeeds even though both stride exclusions are valid. The new memory allows charges outside the original language.

The [review witnesses](../examples/d2/d222/review.json) are stored separately. Keep [D222Baseline.wl](D222Baseline.wl), D213Ingredients.wl, D28Clocks.wl and D24Evolution.wl beside the notebook. Run `WolframKernel -noinit -noprompt -script D222BaselineTest.wls` here to test both inputs, navigation, all 30 tasks and 30 weighted sums. Finite demonstrations illustrate the proofs. The notebook never invokes Lean, an optimizer or a model.

Open [D221Depth.nb](D221Depth.nb) and choose **Evaluation → Evaluate Notebook**. Machine 40338 admits a three-bit insertion called W. Its depth is the number of consecutive W blocks you can remove from a value. Explore the [frozen search](../milestones/D221-protocol.md) and [recorded measurements](../examples/d2/d221.json) offline.

1. In **Search**, compare the two ways to read the high end of a word. Each search tests 2,509 encodings. The selected padded reader gains three units for every W. The finite reader gains two.
2. In **Orbit**, use 1037 and move the marker from tick 0 to 8. Depth rises from 0 to 4 while the old counter D falls from 6 to 0. **Read this value** opens the selected tick in the bit reader.
3. In **Insert W**, choose 65 and add two copies. The resulting values are 526 and 4213. These are new inputs. The preceding orbit example follows one input through time.
4. In **Bit reader**, click **2**. There are no written digits above the low pair. **Padded** charges one for the first implicit zero and stops at the second. **Finite** charges nothing.
5. In **Challenges**, select **Padded**, set both menus to 8 and choose **Previous maximum**. For start 349 the proposed score reaches 10 after eight ticks, exceeding the previous maximum of 9. This refutes that inequality. Establishing a bound for all future ticks requires a separate argument.

Keep [D221Depth.wl](D221Depth.wl), D220Search.wl, D28Clocks.wl and D24Evolution.wl beside the notebook. Run `WolframKernel -noinit -noprompt -script D221DepthTest.wls` here to check both input cells, all five tabs, 256 insertions and the 288 reader counterexamples.

Open [D220Search.nb](D220Search.nb) and choose **Evaluation → Evaluate Notebook**. Explore how two searches recover known local laws for machine 40338 from the six scanner rows. The lab receives the forms of the searches. It has to find the bit maps and the counter rules.

1. In **Results**, compare **block** with **no-block** and **counter** with **no-counter**. The search finds nine maps for 25902 but no matching counter under the current conditions. Select **proof** to see the inductions in the supplied argument and the two claims it still assumes.
2. In **Blocks**, use the upper word $y=16$ and the low pair 01. They give $x=65$. Inserting V gives 521, then one tick gives 1302. The other route ticks first, giving 162, then inserts V and also reaches 1302. Switch to W to see the low pair change.
3. In **Counters**, select the row for $x$. Rule 905 assigns scores 4, 2, 5 and 4 to $x$, $F(x)$, $V(x)$ and $W(x)$ respectively. Rule 908 adds one to each score at the end. Choose **Empty** to see how the terminal charge works when no upper digits remain.
4. In **Try a rule**, select **905** and toggle the rightmost bit. Rule 906 already fails at $x=1$. Toggle the other end charge to get 908. The notebook checks only the 32 inputs below 64 ending in 01 or 10. A failing input rules out that assignment. Passing the sample leaves the general claim open.
5. In **Tail checks**, select a row and change the input bit. Follow the link to the next row and inspect the inequality for the two charges and credits. The six rows in the [public report](../examples/d2/d220.json) describe how the [Lean proof](../lean/D220Counter.lean) handles tails of every length.

Keep [D220Search.wl](D220Search.wl), D28Clocks.wl and D24Evolution.wl beside the notebook. Run `WolframKernel -noinit -noprompt -script D220SearchTest.wls` here to check the notebook inputs, navigation, arithmetic and credit transitions. From the lab directory run `python3 -B -S d2.py search --check examples/d2/d220.json` for the separate full replay. The viewer runs offline and never invokes Lean or a solver.

Open [D219Obligations.nb](D219Obligations.nb) and choose **Evaluation → Evaluate Notebook**. The viewer uses the [public report](../examples/d2/d219.json) to show what survives a deletion and what a conditional argument still owes.

1. In **Results** select **Remove discovery**. The 315 proof mentions this lemma and the arithmetic tactic misses it. Read **Mentions** to locate the unused line. The argument still checks when the lab deletes the lemma and that line. Each deletion starts afresh. A failed deletion leaves open other ways to prove the same result.
2. Select **Follow the answers** in Results. For 7998, click either claim and toggle **Before answers** and **With answers**. The original proof stays conditional. The two checked answers complete it. Compare **Assume the goal** and **Assume False** in **Obligations**.
3. In Obligations choose **Original height** and click **boundH**. Select **Compare changed height**. The same name now refers to a different measurement and the host assigns a different obligation ID. Neither 40338 submission supplies its own height bound.
4. In **Two heights**, move the highest 1 left while keeping the low pair fixed. The original measure stays constant. The changed measure counts every upper digit and sometimes adds one for padding. A [separate Lean control](../lean/D219Width.lean) shows why a bound on the changed measurement already forces repetition once the orbit reaches the alternating phases.

Keep [D219Obligations.wl](D219Obligations.wl) and D24Evolution.wl beside the notebook. Run `WolframKernel -noinit -noprompt -script D219ObligationsTest.wls` here to check the notebook, navigation and bit arithmetic. To regenerate and compare the underlying proof checks, run `python3 -B -S d2.py obligations --check examples/d2/d219.json` from the lab directory. The notebook itself never launches a solver.

Open [D218Credit.nb](D218Credit.nb) and choose **Evaluation → Evaluate Notebook**. D2.18 asks whether a checked argument contributed anything beyond its attached solver plan. The examples are hand translations. The full [40338 proof](../../notes/40338-termination.md) is the reference for the partial translation.

1. In **Results**, compare **bridge** and **unused** on 315. The extra lemma, **discovery**, passes Lean but the final theorem has no dependency on it. The plan alone also settles 315. In **Proof**, follow **Goal** back to its direct references. **Used** tracks transitive dependencies in Lean. **Reproof** tests each used lemma separately with the arithmetic tactic `omega`. Choose **clock** to inspect **weaken**, which Lean uses and the tactic can reprove. A miss leaves other arguments open.
2. Choose **phase** and read **pending**. The 40338 argument assumes two claims. Every orbit in the two phases eventually encounters a short ending or a permanent block, and its height stays bounded. Click the references to see the precise premises. In **Entry**, watch 64 lose one trailing zero per tick until it reaches 250. Choose **See entryEven** to follow the induction.
3. In **40338**, choose 65. At ticks 2 and 3 the defect count stays at zero while the value grows from 213 to 238 and the height rises from 6 to 7. Choose **Bit fold** to compare direct counting from the low end with building a function from the high end. Try start 1 at tick 0 for an empty upper word.
4. In **Blocks** compare a short start with the value obtained by adding a permanent three-bit block. Select **V** and then **W**. Removing V lowers the defect count. Removing W preserves that count but lowers every later height by three. Click **shorter** or **close** to see the corresponding proof step.

Keep [D218Credit.wl](D218Credit.wl), D28Clocks.wl and D24Evolution.wl beside the notebook. It reads the [saved public report](../examples/d2/d218.json) and recomputes examples locally. Run `WolframKernel -noinit -noprompt -script D218CreditTest.wls` here to exercise the notebook. From the lab directory run `python3 -B -S d2.py credit --check examples/d2/d218.json` to repeat the separate Lean and solver checks. Run `python3 -B -S -m oel.d218replay` there to [complete the conditional proof](../lean/D218Correspondence.lean) with the two premises supplied by the existing library. The lab keeps its partial verdict on the original submission.

Open [D217Proofs.nb](D217Proofs.nb) and choose **Evaluation → Evaluate Notebook**. D2.17 lets a submission introduce a measurement, state intermediate lemmas and give an argument for each. These public examples were written by hand.

1. In **Overview** select **clock**. Choose **Goal**, follow **phase** in the **Uses** column and switch between **Proposal** and **Lean**. In **Compare**, choose **clock / broken**. Click **broken** to find where adding one to the clock formula fails. In **Clock** compare ticks 5 and 6 on the three-position dial.
2. In **Reader**, the proposer supplies seven of ten destinations on 315. Select **4** to see why that completion must fail. The price must rise from input 16 to image 36. Select **6** to see the fitted charges. Choose **short** to see what a smaller budget misses.
3. In **Bridge**, keep start 4 and tick 0. The price rises from 4 to 6, then falls to 4. The larger of consecutive prices stays at 6. Select **cap on halving** and **cap on 315** to see the same lemma used twice. Compare **bridge / stride** to see why the single price fails.
4. In **Windows & locks** choose **Lock 13814** and change the upper part H. With H = 2 the right orbit starts at 73 and reaches 1865 after six ticks. Its five low bits return even though the full value changes. **Partial** counts only this conditional low-bit result. Compare both window controls from 153 to see why a four-tick width bound fails on 14247.

Keep [D217Proofs.wl](D217Proofs.wl), D213Ingredients.wl, D28Clocks.wl and D24Evolution.wl together. The notebook reads the [public report](../examples/d2/d217/report.json) and [window and lock controls](../examples/d2/d217-local.json). It displays the submitted text as data, recomputes examples and checks the reachable stacks and low-bit transitions. Run `WolframKernel -noinit -noprompt -script D217ProofsTest.wls` here to check the notebook. From the lab directory run `python3 -B -S d2.py proofs --check examples/d2/d217` and `python3 -B -S d2.py proof-facts --check examples/d2/d217-local.json` to repeat the separate verification in Lean.

Open [D216Gate.nb](D216Gate.nb) and choose **Evaluation → Evaluate Notebook**. The [D2.16 gate](../lean/D216Gate.lean) checks a submission against a scanner and a single goal fixed by the host. The 13 controls produced five proofs, five rejections, two unsupported submissions and one search miss.

1. In **Controls** click **Proved** beside **A proof term with a local fact**. The term proves escape from zero on the known successor 21566. Click **swap** and **opposite** to see the same term rejected when the host changes the scanner or the claim.
2. In **Submission** choose **either** and click **Why reject Either?** A general argument proves the disjunction on any valid scanner without classifying it. In **Claims** compare the quantifiers. Cycles requires repetition on every orbit. Escape needs one fixed start whose orbit eventually stays above each bound.
3. In **Submission** choose **conflict** and click **Trace 1**. The one-state reader must charge more for 2 than for 1. Choose **memory** on the same scanner 315 to see the fitted price at a stride of two. Choose **strict** to inspect the six credit inequalities for 21566, then **See orbit** to vary the bound.

Keep [D216Gate.wl](D216Gate.wl), D213Ingredients.wl, D28Clocks.wl and D24Evolution.wl together. The viewer reads the [saved report](../examples/d2/d216/report.json) and displays submissions as data. It recomputes price obstructions, credit checks and short traces locally. Run `WolframKernel -noinit -noprompt -script D216GateTest.wls` here to check the 13 verdicts and notebook controls. From the lab directory run `python3 -B -S d2.py gate --check examples/d2/d216` to replay the solver and Lean checks.

Open [D215Transfer.nb](D215Transfer.nb) and choose **Evaluation → Evaluate Notebook**. [D2.15](../milestones/D215-protocol.md) checks whether the unchanged D2.14 generator can handle a second statement. The price theorem concludes that a value repeats. The clock theorem assumes a return and asks what divides its time.

1. In **Transfer**, **Unsupported** means that the frozen generator cannot state the clock goal. Compare the [clock extension](../oel/d215clock.py) with the [direct Lean proof](../lean/D215Direct.lean) in **Physical lines** and **UTF-8 bytes**. The extension adds three proof steps. It reuses the code that connects rules and none of the mathematical steps in the price argument.
2. Choose **Compare tactics on Clock**. Click any **Open** result. Lean received the statement but that invocation left a goal unsolved. Compare **Std** with **D214Base** in the same column, then inspect both controls. In the three separate induction trials a person specifies the induction variable.
3. In **Clock**, keep modulus **3** and starting label **2**. At tick 3 the label returns but the value differs. At tick 6 both return. Choose return tick **5** to see why the final step cannot assign label 1 to a value that already has label 2. Try **0** to check the case with no steps. Open **Proof steps supplied by the clock extension** to follow the general argument.

Keep [D215Transfer.wl](D215Transfer.wl) and D24Evolution.wl beside the notebook. The viewer reads the [saved report](../examples/d2/d215/report.json) offline. Run `WolframKernel -noinit -noprompt -script D215TransferTest.wls` here to check the notebook, all 33 trials, both source sizes and 273 clock settings. The driver runs Lean separately.

Open [D214Rediscovery.nb](D214Rediscovery.nb) and choose **Evaluation → Evaluate Notebook**. [D2.14](../milestones/D214-protocol.md) asks whether a guided search can reconstruct the known argument that a finite-state price forces a repetition. The designers supplied the reader model, the tests, the induction method and the proof rules. **Overview** shows what the search selected. The two M14 readers enter after the general proof.

1. Click **A one-tick price rise**. On **315**, starting from **4**, the values are 4, 6, 9 and the prices are 4, 6, 4. Choose tick **1**. Its price exceeds the starting price. The proof samples every second tick. The value 9 repeats at ticks 2 and 4. Switch to **23649** and watch the value rise from 68 to 102 as the price falls from 15 to 12. Open the bit table to inspect the charges.
2. In **Bit price** compare the last two rows under $2^n$. An input of 1 breaks the bound if a bit can cost zero. In **Sampling**, see why $i g$ needs $g>0$. In **Comparison**, allowing a tie or a decrease admits 10 of the 16 tested pairs. The table below shows what happened when the search lost one option or rule at a time.
3. In **Proof** follow step **11** back to **10** and **2**. The pigeonhole principle gives equal sampled values. Strictly increasing sample times put them at distinct ticks in the original sequence. The [generated Lean theorem](../examples/d2/d214/D214Schema.lean) applies to arbitrary sequences of natural numbers satisfying the hypotheses.

Keep [D214Rediscovery.wl](D214Rediscovery.wl), D213Ingredients.wl, D28Clocks.wl and D24Evolution.wl together. The viewer reads only the [D2.14 report](../examples/d2/d214/report.json), checks the saved choices and rejection examples, and computes traces locally. Enter decimal starts from 0 through $2^{256}-1$ and press Return. Run `WolframKernel -noinit -noprompt -script D214RediscoveryTest.wls` here to check the notebook and controls. The search and Lean replay run separately.

Open [D213Ingredients.nb](D213Ingredients.nb) and choose **Evaluation → Evaluate Notebook**. The [D2.13 comparison](../milestones/D213-ingredients.md) asks which part of a proof the search supplied on six familiar scanner tables. The lab provides the operations, the price solver and the proof test. **Generate** selects a memory definition and fits its charges.

1. In **Tables** on **23649**, compare the scanner rows with the three states of `scan(bit)`. Choose **Follow this reader**. For input **1** the reader charges one for the bit and two for ending in state 2. Click **Read** at tick 1. The image **2** has two bits and no end fee. Both prices are 3. Try **68** to see the value grow to 102 while the price falls from 15 to 12.
2. In **Search**, click **× 2** under **Remove** on **23649**. Both gaps fail on input 1. Switch the run to **Restore**, then **Without**. The five-state replacement `lag(scan(bit))` charges the same price as Generate on every input. On **25902** choose **Without** and click **Read x = 21** to compare two genuinely different prices. Open the **M11** section in Search for the separate marked-run checks.
3. In **Transfer**, keep **23649** as the target row. Click the counts under **From 11502** and **From 25902** to compare `scan(bit)` with `parity(bit)`. Only the definition travels. The target fits its own prices. On **7998** the base already works, so none of the borrowed definitions gets tried. On **315** every run ends without a proof under this budget. D2.7 below uses a different search.

Keep [D213Ingredients.wl](D213Ingredients.wl), D28Clocks.wl and D24Evolution.wl together. The viewer checks the [local report](../examples/d2/d213-ingredients.json), rebuilds the memories and verifies the saved price-rise examples and comparisons with Generate. Enter decimal inputs from 0 through $2^{256}-1$. Run `WolframKernel -noinit -noprompt -script D213IngredientsTest.wls` here to exercise all 62 runs and the navigation controls. The notebook displays Python’s proof verdicts. Search and Lean replay run separately.

Open [D212Directions.nb](D212Directions.nb) and choose **Evaluation → Evaluate Notebook**. The [matched comparison](../milestones/D212-protocol.md) reverses the order seen by the reader while keeping the scanner, 65,535 starting inputs and first-hit labels from D2.9 fixed.

1. In **Bounds** choose width **16**, **Allow empty** and **Clock**. The largest clique has size 100 low first. High first reaches 114 with a ceiling of 225. This proves a strict difference in maximum clique size on this sample. It leaves the minimum reader sizes open. Click **38** for the high-first comparison at cut 9 or **23** for low first at cut 8.
2. Choose **Route**. Low first reaches 85. High first found 66 directly, and the 68-prefix set from **Nonempty only** still works when empty endings are allowed. The high-first ceiling of 135 leaves the intervals overlapping.
3. With **Route** and **Allow empty**, click **Inspect pair** on the high-first row. The prefixes 1 and 10 already force different entrances, so ε works. Enter `01` as the suffix and press Return. Open **Append one suffix bit at a time** to see how padding changes the starts to 5 and 9. Click either input for its full **Orbit**.

Keep [D212Directions.wl](D212Directions.wl), D29Routes.wl, D28Clocks.wl and D24Evolution.wl together. The viewer checks the [published report](../examples/d2/d212-directions.json) offline. Run `WolframKernel -noinit -noprompt -script D212DirectionsTest.wls --full` here to reconstruct all 65,535 starts and check 148,918 prefix pairs, counting repeats across cuts, directions and suffix rules. The 401-state low-first bounds below use longer inputs outside this comparison.

Open [D211Gaps.nb](D211Gaps.nb) and choose **Evaluation → Evaluate Notebook**. On 14031 a low-first reader needs **at least 401 states** to distinguish the two entrances to the first zero. A Positive three-phase clock needs **at least 401 states** too. The gap between any two distinct lengths from 0 through 400 appears in the [witness table](../examples/d2/d211-gaps.csv). Appending the same ending to both runs of zeros can force different answers, so the reader must remember which prefix it saw. The bound leaves open whether a finite reader works at every width.

1. In **Compare** choose **0 and 1**. For **Route** the ending 1 gives 1 and 2. Both hit zero in one tick. Switch to **Clock**. The ending 5 gives 5 and 10, with first hits after 3 and 7 ticks and forced phases 0 and 2.
2. Choose **6 and 12**. In **Lift** follow six inverse scans from 9 to 85. In **Paths** the two inputs 5,440 and 348,160 arrive at 9 and 576 together at tick 6. Click **Shorter hits** or **Longer hits** and step back once to inspect the entrance. Choose **5 and 11** to see why an odd position doubles the ending.
3. In **Lengths** enter any two lengths $0 \le k < j \le 400$. In **Gap** choose $0 \le k \le 400$ and $1 \le d \le 400$ to compare $k$ and $k+d$. Press Return after entering each number. Try **Gap 400 at 400**. **Evidence** lists the base inputs before the delay. Click an ending to replay that witness at the selected position.

The [viewer](D211Gaps.wl) uses D28Clocks.wl and D24Evolution.wl locally. It reads the published CSV, reconstructs exact integers and verifies the selected paths through their first zeros. Run `WolframKernel -noinit -noprompt -script D211GapsTest.wls --full` here to replay all 800 base pairs in 1,023,461 ticks. Omit `--full` for the interface, byte scanner and selected lift tests.

Open [D210Continuations.nb](D210Continuations.nb) and choose **Evaluation → Evaluate Notebook**. The [D2.10 audit](../milestones/D210-continuations.md) revisits the D2.9 sets that mix prefix lengths. It asks which positive high parts $h$ distinguish two prefixes when appended to both. **Route** compares the entrances to the first zero. **Clock** compares the forced starting phases $-t \bmod 3$ from the first hitting times $t$.

1. In **Recurrence** at 16 bits, **First 1** gives 600 route pairs. Click **600**. The empty prefix and a single zero produce 1 and 2. Enter 3 for $h$ to see another distinction. Click either number for its **Orbit**. Choose **Only choice** to browse the seven pairs for which 1 is the only separating ending at this width. **Endings** shows where each $h$ recurs and which values differ only by a binary shift.
2. In **Zero prefixes** choose **0 and 6**. Of 90 endings that make both paths hit zero, 26 force opposite entrances. The first is 9. Compare **6 and 12**. In the 16-bit window only 9 gives two hits and their entrances agree.
3. In **Lift** choose $K=6$. Taking six inverse steps from 9 under the unshifted 1494 scanner gives $h=85$. The inputs 5,440 and 348,160 recover 9 and 576 at tick 6. At $K=5$, doubling $h$ gives the same inputs. These examples keep one gap fixed and include starts outside the panel. They leave open whether any finite reader works at every width.

The [viewer](D210Continuations.wl) uses [D29Routes.wl](D29Routes.wl) and its dependencies. It checks both [D2.9](../examples/d2/d29-routes.json) and [D2.10](../examples/d2/d210-continuations.json) locally. Run `WolframKernel -noinit -noprompt -script D210ContinuationsTest.wls --full` here to check the controls, all 13 Lift positions, 20,962 mixed-set pairs and 676 zero-prefix pairs across widths 4–16.

Open [D29Routes.nb](D29Routes.nb) here and choose **Evaluation → Evaluate Notebook**. The [14031 comparison](../milestones/D29-routes.md) asks how many states a reader needs to recognize the last step before the first zero, or to advance a three-phase clock on every step from a positive input.

1. Choose **Work through 6 and 7**. With low bits first, append 1 to the prefixes 01 and 11. The paths $6 \to 14 \to 2 \to 0$ and $7 \to 1 \to 0$ force different routes and different phases. Enter 2 for the high part $h$ to see the same prefixes give matching answers on 10 and 11. Click a starting number for its full **Orbit**.
2. In **Bounds** select width **16**. The saved sets require at least **84 states for Route** and **99 for Clock**. Click **23** in either row to see the best single cut at eight bits. The graph coloring limits the size of a pairwise conflicting set. It supplies no reader construction.
3. In **Pair** choose **Route → All cuts**. Prefixes 1 and 2 give the empty word and a single zero. With $h=1$ the inputs 1 and 2 take different routes but have the same phase. Select **Clock**, then prefixes 1 and 3. Inputs 1 and 3 reach zero via the same entrance with different phases.

Keep [D29Routes.wl](D29Routes.wl), D28Clocks.wl and D24Evolution.wl beside the notebook. The viewer checks the [published report](../examples/d2/d29-routes.json) and recomputes the selected witnesses. Run `WolframKernel -noinit -noprompt -script D29RoutesTest.wls` here. Append `--full` to check all 65,535 starts and 26,590 prefix pairs, including repeats across widths and cuts. From the lab directory, run `python3 -B -S d2.py routes --check examples/d2/d29-routes.json --replay` to reconstruct the search, verify graph colorings and replay the Lean checks.

Open [D28Clocks.nb](D28Clocks.nb) here and choose **Evaluation → Evaluate Notebook**. The [clock search](../milestones/D28-protocol.md) asks whether a reader can label every integer so that each eligible step advances the label by one modulo $g$. Click any cell in **Results** to inspect its evidence. A clock restricts the lengths of cycles whose steps are all eligible. It leaves eventual repetition open.

1. On **315** select **Positive** at $g=2$ and choose **Follow the clock**. The four-state reader tracks the parity of the trailing zero count. Click a tick in **Orbit** to see how **Bit scan** discards the first emission and trims high zeros.
2. On **1494** at $g=3$, try **11** and then **3**. The phase is width modulo three. Both scopes require the step $3→0$ and skip $0→0$. On **18015** the phase is $(\mathrm{width}+1)\bmod 3$ on positive inputs and zero at zero.
3. On **14031** at $g=3$ choose **Moving**. The cycle $0→1→0$ rules out a clock of any size. Switch to **Positive**. The step from zero is exempt. Nine inputs exclude readers through four states. **Evidence** shows how many transition tables still permit some phase assignment after each input.

Keep [D28Clocks.wl](D28Clocks.wl) and [D24Evolution.wl](D24Evolution.wl) beside the notebook. The viewer reads the [published panel](../examples/d2/d28-clocks.json) offline, verifies the six successful clocks, checks 89 cycle obstructions and reconstructs the finite tests for minimum sizes and five bounded misses. Enter decimal seeds from 0 through $2^{256}-1$. Run `WolframKernel -noinit -noprompt -script D28ClocksTest.wls` here for native tests. From the lab directory, run `python3 -B -S d2.py clocks --check examples/d2/d28-clocks.json --replay` to reproduce the search counts and replay the [Lean proofs](../examples/d2/D28Clocks.lean).

Open [D27Discovery.nb](D27Discovery.nb) here and choose **Evaluation → Evaluate Notebook**. The [D2.7 test on scanner 315](../milestones/D27-discovery.md) asks whether a search given just six scanner rows can build a price that proves every orbit eventually repeats. **Comparison** shows where Guided, Random and Size order found their first proof. The earlier [M14 reader](../examples/m14/315.json) is a separate reference.

1. In **Prices** choose **68**. The next values are 102 and 153. Guided and Random charge 14, 8 and 10. Size order and M14 charge 12, 10 and 8. With 2, 1 and 0 trailing zero bits, the price difference is +2, −2 and +2. Both prices fall by 4 over two ticks. Their adjacent sums $Q$ agree and fall from 22 to 18. Choose **0** to see the fixed point.
2. In **Orbit** select **M14 reference** and seed **4**. Each color follows one time class. The first price rises from 4 to 6, then returns to 4. Choose **1** and turn on **Experiment without end fees**. The altered price rises over two ticks. Click **Read bits** for tick 0 and restore the fees. The fee of one for ending in state 2 repairs this example.
3. In **Certificate** follow the numbered links to see how each bound covers the next step and how the graph handles the last significant bit. The **Regressions** tab separately checks [two synthetic examples](../milestones/D27-history.md) where words with the same visible effects can leave different history registers.

Both prices are in [Claude’s original results](https://github.com/smangano/numlogic/blob/0e23dfb/claude/automata/results/neo/wdfa-315.txt#L14-L15). Guided matches the second table exactly after merging identical states 0 and 5. Claude observed that the two archived prices give **one proof**. For positive inputs the difference is twice a phase determined by the parity of the trailing zero count. Every tick flips the phase, so the difference stays constant over two ticks. Use [the Lean comparison](../examples/d2/D27Agreement.lean) to inspect the formal statements.

The [viewer](D27Discovery.wl) reads the [search](../examples/d2/d27-discovery.json) and [regression](../examples/d2/d27-history.json) files locally. It reconstructs compiled readers, compares prices on all canonical words, rechecks finite graph inequalities and verifies the history examples. Seed input accepts decimal integers from 0 through $2^{256}-1$. Keep D26Invention.wl, D25Generated.wl and D24Evolution.wl beside it. Use the driver to replay search and Lean proofs. Run `WolframKernel -noinit -noprompt -script D27DiscoveryTest.wls` here for the native tests.

Open [D26Invention.nb](D26Invention.nb) in this directory and choose **Evaluation → Evaluate Notebook**. The [D2.6 comparison](../milestones/D26-protocol.md) asks whether OEL can learn what to measure on a separate set of machines. **Comparison** distinguishes large inductive sets accepted by Z3 from short proofs checked in Lean. Click the teal counts to inspect examples.

* **Library** lets you inspect how a recipe becomes an inequality. Enter **B001** and press Return. Recipe 1 subtracts the two update rows for state 1 on bit zero. Its coefficients are $(-1,-2)$. The smallest observed value is $-6$, giving $-L-2R\ge -6$. In **Origins** compare how often each rule supplied a condition with how often it appeared in the proof.
* In **Base failure** select the first helper. Every base condition that holds on the 31 required endpoints also accepts the hypothetical point $(s,L,R,H)=(1,-3,6,-1)$. Reading zero breaks the goal. The new inequality excludes this point. Try **Word trace** with 0101 to see an actual run from the start.
* In **Proof** enter **B007**. Learned reached a closed set but ran out of checks while shortening it. Select **Preimage** or **Random tight** to see the same two extra conditions. Both were available to Learned. This explains why 100 closed sets and 99 credited proofs coexist.

The [viewer](D26Invention.wl) reads the [training](../examples/d2/d26-train.json) and [held-out](../examples/d2/d26-test.json) records. Keep D25Generated.wl and D24Evolution.wl beside it. It recomputes the selected rules’ training gains, finite obstructions, deterministic additions, membership of the random offers in their pools and comparison totals. Use the driver to replay the selection, random draws, solver and Lean proofs. Run `WolframKernel -noinit -noprompt -script D26InventionTest.wls` here for the native viewer tests.

Open [D25Houdini.nb](D25Houdini.nb) in place and choose **Evaluation → Evaluate Notebook**. **Coverage** counts distinct machines proved by the earlier policies and by the direct method. The budgets differ. In **Elimination** enter **M1360**, press Return and choose **Last**. Reading zero makes the goal fail on a state that survived all earlier removals. This rules out a proof from any conjunction of these conditions without a helper. Switch to attempt 2, then **Proof attempt** and **Short proof**. Use **Word trace** for sequences from the actual start.

The [Lean exclusion](../examples/d2/HoudiniVisible.lean) covers every conjunction of the 528 conditions available without H on **M1305**, **M1360** and **M1425**. The inequality thresholds range from −2 to 3. Adding just $L+R\ge5$ lets all three machines use [the same Lean-checked proof without H](../examples/d2/HoudiniThreshold.lean). The invariant combines $L\le R$, $L\ge1$ and $L+R\ge5$. We supplied the extra condition by adding the two helper bounds in the D2.5b generator, which cancels H. This separate check illustrates how much the choice of language matters.

In **Short proof** compare **M1300** and **M1321**. Both need just two extra clauses with H. Without H the first takes three clauses and the second takes four, exceeding the earlier search limit. In **Word trace** select **Without H** to see how a longer proof can track the same run.

The notebook loads [houdini.json](../examples/d2/houdini.json), [generated.json](../examples/d2/generated.json) and [generated-learning.json](../examples/d2/generated-learning.json) using the D25Houdini, D25Generated and D24Evolution Wolfram packages. It recomputes the eliminations and checks the surviving sets against their recorded digests. Use the Python driver for Z3 checks and Lean replay. Run `WolframKernel -noinit -noprompt -script D25HoudiniTest.wls` from this directory for the native notebook test.

Open [D25Generated.nb](D25Generated.nb) in this directory and choose **Evaluation → Evaluate Notebook**. The [generated comparison](../milestones/D25b-generated.md) uses 1,800 training machines and 360 test machines. Change the budget to compare successful test runs in **Comparison** and distinct machines proved in **Coverage**. Filter **Pairs** by minimum clause count and click a gain or loss to inspect its proof. **Training** shows the population split and the weights learned from the earlier searches.

In **Coverage**, **Exclusive** counts machines only one policy solved by the selected budget, considering both replicas. Choose **All** and **Full budget** to see the 103 distinct machines solved across all policies. Click **M0180** in the Guided row under **Example** to inspect replica 2, where Guided found a proof at proposal 54.

In **Machine**, type **M1441** and press Return. Open **Minimum** to see why every pair of clauses in the fixed grammar that accepts the sampled prefixes still admits at least four states it must exclude. Pick another helper to see how the shorter candidate changes. **Word trace** follows concrete inputs from the real start. The viewer reads the [population](../examples/d2/generated.json) and [results](../examples/d2/generated-learning.json) locally. It needs [D24Evolution.wl](D24Evolution.wl) and [D25Generated.wl](D25Generated.wl) beside the notebook.

Open **Training** and click **M1629 #66** to compare two three-clause proofs. The search replaced the reference bound $R\le 0$ with $2L+R\le 1$, admitting additional states while preserving both gap constraints.

Run `WolframKernel -noinit -noprompt -script D25GeneratedTest.wls` here to test the notebook. Append `--lower` to check all 2,160 lower certificates separately in Wolfram. The [Python and Lean replay](../milestones/D25b-generated.md) checks the search histories and the actual proofs.

Open [D25Learning.nb](D25Learning.nb) in this directory and choose **Evaluation → Evaluate Notebook**. The [comparison](../milestones/D25-learning.md) uses the saved D2.5 runs and D2.4 histories. Choose **Ratio**, click **79** for Retained on seed 7, then choose **This decision**. Use **Decisions** to compare the first disagreement at proposal 33 with Winners on the same seed. **Weights** shows the excluded tasks and feature weights. **Earlier failures** replays what happens when a shared clause is removed from a D2.4 proof. For the proof found by the simpler policy, choose **Two phases** and click **46** for Low cost on seed 6.

Use `D25LearningData[]` for the bundled [comparison](../examples/d2/learning.json) or `D25LearningView[path]` for a local report with the same plan and training history. The [viewer](D25Learning.wl) checks recorded parent votes, reconstructs the Winners and Retained weights and verifies the concrete failures. Use the Python driver to reconstruct the shuffle and search and to replay the proofs in Lean. Test here with `WolframKernel -noinit -noprompt -script D25LearningTest.wls`.

Open [D24Evolution.nb](D24Evolution.nb) beside [D24Evolution.wl](D24Evolution.wl) and choose **Evaluation → Evaluate Notebook**. In **Comparison** select **Ratio**, then click **33** for guided evolution on seed 1. In **Lineage** follow parent #16. In **Step test** try each bit, then choose **Last** to see how #33 excludes the state that broke #16. Compare the hand solution in **Reference**. Change the budget to see how the paired outcomes and archive change. **Word trace** follows up to 32 actual bits from the start.

Use `D24EvolutionData[]` for the [saved run](../examples/d2/evolution.json) or `D24EvolutionView[path]` for a local report. The offline viewer checks the schedule, links, archives, failed steps, refuting words and counts. Use the [driver](../milestones/D24-evolution.md) for search reconstruction and Lean replay. Test here with `WolframKernel -noinit -noprompt -script D24EvolutionTest.wls`.

Open [D2ProofMemory.nb](D2ProofMemory.nb) beside [D2ProofMemory.wl](D2ProofMemory.wl) and choose **Evaluation → Evaluate Notebook**. In **Queue**, choose **At arrival** for #7. Step forward to #12 and follow its proof link. **Comparison** counts only proofs available by the selected step of the [three-policy run](../examples/d2/proof-memory.json). In **Strengthening** the lab gets [each weak inequality in isolation](../examples/d2/strengthening.json). Change the gap from 0 to 1 on #7, compare the two searches, then try #2 for an actual refuting word.

Use `D2ProofMemoryData[]` and `D2StrengtheningData[]` for the two reports or `D2ProofMemoryView[proofPath, strengtheningPath]` for another matching pair. Inspect the [generated Lean proof for #7](../examples/d2/Strengthen07.lean). The offline viewer checks the arithmetic, proof dependencies and counts. Use the [driver](../milestones/D2-proof-memory.md) for Lean replay. Run `WolframKernel -noinit -noprompt -script D2ProofMemoryTest.wls` here for the notebook tests.

Open [D2Counterexamples.nb](D2Counterexamples.nb) beside [D2Counterexamples.wl](D2Counterexamples.wl) and choose **Evaluation → Evaluate Notebook**. The [saved run](../examples/d2/counterexamples.json) compares five treatments of the same proposal stream. In **Overview**, vary the prefix and compare Lean calls, recorded proofs and elapsed time. **Filters** identifies disagreements and adds an untimed comparison with the shortest words available at the same pool size. **First transfer across pairs** opens a claim screened out by a word from another pair of expressions. Follow the source number to see the earlier refutation, or use **Word ledger** to find later uses. **Claim** accepts up to 64 literal bits and traces both measurements. Leave the field blank for the empty word.

Use `D2CounterexamplesView[path]` to open a local report or `D2CounterexamplesData[]` to obtain the bundled data. The viewer checks the recorded links, totals and arithmetic on the words. Independent proof verification remains in the driver. Test with `WolframKernel -noinit -noprompt -script D2CounterexamplesTest.wls` from this directory.

Open [D2Memory.nb](D2Memory.nb) and choose **Evaluation → Evaluate Notebook**. Keep [D2Memory.wl](D2Memory.wl) beside it. Try three views of the [saved history](../examples/d2/memory.json).

1. Select #6 under **Provenance**. At history 6 the viewer shows the recorded verdict. Choose **Latest** to see the date on the full export's Lean replay receipt. The offline viewer checks the receipt's links. To check the proofs independently run `python3 -B d2.py memory verify examples/d2/memory.json --replay` in `orbit-evolution-lab/`.
2. Under **Connections** follow the responses to #4. The earlier equality fails on the word 0. **Evidence** shows that both #6 and #14 pass that particular test. The strict inequality in #14 still fails on the empty word. Only #6 supplies a premise for #7. Code imports and declared parents have separate links.
3. Choose **Latest → Comparison**. The [paired controls](../examples/d2/comparison.json) try a supplied update first or spend the same attempt on a fresh candidate. At 8 attempts the search with the known countdown update succeeds on 16 seeds versus 1 without it. At 15 attempts the search with the unrelated update succeeds on 2 seeds versus 4 without it. Choose **Full budget** to see both runs succeed on all 16 seeds. Expand either helper to inspect individual pairs. This measures the effect of trying a supplied update first on a known problem. No evolution was run.

Use `D2MemoryView[historyPath]` for a local export or `D2MemoryView[historyPath, comparisonPath]` for a matching report. Each file can be up to 32 MiB. Older exports still show recorded verdicts. `D2MemoryHistory[6, historyPath] // Dataset` returns the first six records. The slider hides later entries and suppresses reports attached to the complete history. Export a separate prefix for blind review. Test with `WolframKernel -noinit -noprompt -script D2MemoryTest.wls` from this directory.

Open [D2Countdown.nb](D2Countdown.nb) and choose **Evaluation → Evaluate Notebook**. Keep [D2Countdown.wl](D2Countdown.wl) beside it. The workbench loads the [four saved controls](../examples/d2/report.json) offline. Try **7** on the original and step forward twice to see the width rise as the number of ones falls. Choose **1**, open **Bit scan** and switch between **Original** and **Reset to A**. The same local weights lead to different final states. **Proof audit** shows the proposed program, balance equations and saved conclusion. The notebook simulates examples without rerunning Lean.

The seed box accepts decimal integers from 0 through $2^{256}-1$. After loading the package, evaluate `D2Trace["original", 7] // Dataset` for a reusable trajectory. Other IDs are `"broken"`, `"zero_drop"` and `"reset"`. Run `WolframKernel -noinit -noprompt -script D2CountdownTest.wls` from this directory to check the integration.

For the [final blind evaluation of 1494](../experiments/groupings-audit/RESULTS.md), open [BlindAudit.nb](BlindAudit.nb) and choose **Evaluation → Evaluate Notebook**. Keep [BlindAudit.wl](BlindAudit.wl) beside it. The viewer reads the [released table](../experiments/groupings-audit/results.csv) offline. The initial view shows record 21 at seed 2 with a 64-state cap. Switch to 128, select Directed and click record 52. Purple marks the sole word whose exclusion relies on the minimum starting width. Record 1 stays open for every reader.

For the [directed growth experiment](../experiments/groupings-slope/RESULTS.md), open [DirectedSlope.nb](DirectedSlope.nb) and choose **Evaluation → Evaluate Notebook**. Keep [DirectedSlope.wl](DirectedSlope.wl) beside it. The viewer uses only the [saved summary](../experiments/groupings-slope/summary.json). Choose **First 1/4** and compare the memory cost at split 2 with split 29. The open circle at split 30 gives only the verified reader size. Its rate is unknown. The beam table separates the sizes reached from the allowed budgets.

For the [direct reduction experiment](../experiments/groupings-reduction/RESULTS.md), open [GroupingReduction.nb](GroupingReduction.nb) and choose **Evaluation → Evaluate Notebook**. Keep [GroupingReduction.wl](GroupingReduction.wl) beside it. The viewer reads the [saved timelines](../experiments/groupings-reduction/verified/view.json) offline. Start at seed 13 and move the slider back to batches 20–24. Watch the current reader return from 71 states to 66, then drop to 64 and 56. **First minimum** takes you to batch 46, where the search reached 14 states. Change seeds to see which walks stopped above 14.

For the [matched replication](../experiments/groupings-matched/RESULTS.md), open [MatchedGrouping.nb](MatchedGrouping.nb) and choose **Evaluation → Evaluate Notebook**. Keep [MatchedGrouping.wl](MatchedGrouping.wl) beside it. Only the saved [paired summary](../experiments/groupings-matched/summary.json) is loaded. Select **One arm only** to see the two seeds that disagreed. Compare **First hit** and **Smallest reader**, then clear the filter and switch to **Occupied cells**. The notebook recomputes the exact one-sided test from all 16 pairs even when the table is filtered.

For the [expanded 1494 experiment](../experiments/groupings-expanded/RESULTS.md), open [ExpandedGrouping.nb](ExpandedGrouping.nb) and choose **Evaluation → Evaluate Notebook**. Keep [ExpandedGrouping.wl](ExpandedGrouping.wl) beside it. The viewer loads the saved [statistics](../experiments/groupings-expanded/stats.json) and [move graphs](../experiments/groupings-expanded/verified/graphs.json) offline. Start with seed 2 at 64 states. Follow GSSGGG to the final column, then change the cap to 128. Zero means the graph rules out that move sequence. Open the ancestry table at seed 2 and cap 64 to see why attempt 5,438 survived despite costing an extra state. Switch seeds to see how often the same rate came from a different grouping. The direct methods each ran once and share their results across seeds.

For the [1494 grouping pilot](../experiments/groupings-1494/RESULTS.md), open [GroupingPilot.nb](GroupingPilot.nb) and choose **Evaluation → Evaluate Notebook**. Keep [GroupingPilot.wl](GroupingPilot.wl) beside it. The offline [view](../experiments/groupings-1494/verified/view.json) contains the winners and their ancestors. Start with seed 2 and cap 32. Compare Evolution and Directed, expand the two histories and trace a nonnegative input. The cap applies to the reported reader. The evolved reader has a larger ancestor. Rate and K give the slope and extra allowance in the upper bound on width. A counts the possible growth and shrinkage sequences through length eight. Lower values are better. The abstract cycle need not occur along an actual orbit.

For the [M15 scoring comparison](../milestones/M15-scoring.md), evaluate [M15Scoring.nb](M15Scoring.nb) with [M15Scoring.wl](M15Scoring.wl) beside it. Switch presentations with the numbered buttons. The view reads the 32 main runs from the [scoring report](../examples/m15/scoring/report.json) and excludes the 18 separate deletion audits.

For M15, open the standalone [M15Procedures.nb](M15Procedures.nb) and choose **Evaluation → Evaluate Notebook**. Keep [M15Procedures.wl](M15Procedures.wl) beside it. The [proof history inspector](#m15-proof-history-inspector) reads the [saved report](../examples/m15/procedures/report.json). Earlier snapshots and their notebook remain independent.

Keep [OrbitEvolutionLab.nb](OrbitEvolutionLab.nb) and [OrbitEvolutionLab.wl](OrbitEvolutionLab.wl) together. The notebook reads four snapshots from the adjacent `examples` directory, [review.json](../examples/review.json), [calibration.json](../examples/calibration.json), [discovery.json](../examples/discovery.json) and [rediscovery.json](../examples/rediscovery.json). Keep the [M13 plan](../protocol/discovery.json), [M14 plan](../protocol/regeneration.json) and [M14 proof packets](../examples/m14/) in their original locations. Open the notebook in Mathematica or Wolfram Desktop and choose **Evaluation → Evaluate Notebook**. You can inspect the results offline without running Python or Lean.

1. **Try to break a claim.** Switch between the four machines. Use **Previous** and **Next** to move the highlight. Check **Reveal reference** for the measurement, counterexample and proposed proof procedure. For 321 and 25902, compare ticks 4 and 5. For 17169, compare ticks 0 and 2. For 17262, watch the zero mask stay positive on a cycle.
2. **Inspect the evidence.** Select a machine and a case. The highlighted row gives the saved verdict, checker, number of obligations passed and build and check times in milliseconds. Compare the measurement and the individual obligations below the table. On a refutation, step through the recorded counterexample.
3. **Trace a program edit.** Step through the bits of 86. Compare the two register traces and switch between trees to find the leaf that changed.
4. **Compare search capacity.** See how many proposals each method finished per slot. Change the reference to compare this pace with the number of legal trees through that cost.
5. **Inspect the discovery pass.** Filter the [M13 results](#read-the-m13-results) by machine group and outcome. Choose a machine in the scheduled order, then compare the five methods, their costs, distinct proposals and failure witnesses.
6. **Browse the roadmap.** Select M11 through M18 to see a question, acceptance condition and status. The [milestone briefs](../milestones/) describe the work.
7. **Revisit the superseded M13 trial.** In the historical planner, switch between orders A–F and choose which zero-run machine goes first in its pair. Its partner always appears last. Under that design one pass at 30 CPU seconds per slot across five methods and 12 schedules would cost 180 primary and 60 transfer slots. The calculator only changes this estimate.
8. **Inspect the four rediscovery controls.** Compare the [M14 results](#read-the-m14-results) and explore the generated readers on individual seeds.

![The planning notebook highlights tick four on machine 321](preview.png)

These are existing public examples. The checkbox is a teaching aid. The answer data are in the local package, so never give it to a search or use it for blind review.

## Read the M11 results

![The accepted and refuted claims for machine 321. The counterexample starts at 86.](review.png)

- **321** illustrates why the return test needs a delay. The altered premise compares ticks 0 and 2. Step twice from 86 through 171 to 254. At the same seed the accepted premise compares ticks 1 and 3, both 171. The proof for all inputs comes from the counter invariant and the finite return check.
- **17169** shows the weighted method and its Lean kernel replay. **Exact finite** identifies the separately checked finite certificates. Read the obligations to see what each check covered.
- **17262** separates a refuted premise from damaged evidence. Invalid evidence proves nothing about the truth of the submitted claim.
- **13173** compares a conditional reduction with the same reduction after the target proof has been checked. A pending obligation stays visible.

Choose **Reload snapshot** after replacing the file. The panel reads the file again and replaces the display with an error on a failed load. To inspect a different local file or use its data in your own notebook after loading the package, evaluate

~~~wl
path = FileNameJoin[{NotebookDirectory[], "..", "examples", "review.json"}];
ProofReview[path]
review = ReadProofReview[path];
If[FailureQ[review], review, Counts[Lookup[review["cases"], "verdict"]]]
~~~

The reader checks the `oel.review.v1` layout, unique IDs, verdict consistency and every recorded transition, starting at tick zero. It accepts up to 2 MiB, 256 cases, 256 obligations and 256 trace entries per case, and 1024 decimal digits per trace value. A snapshot is a summary. To verify certificates or establish where a summary came from, use the [driver and replay instructions](../README.md). The notebook does not authenticate the file or rerun proofs.

## Read the M12 results

![The trace highlights position 2, where the original program sees two ones in a row.](trace.png)

Run `ProgramTrace[]` and press **Start**, then **Next** three times. The bits read so far are 0, 1, 1. In **Before**, the current run of ones is 2 and its maximum is 2. In **After**, the current run of zeros is 0 and its maximum is 1. Each step processes one more bit of the same number. No scanner tick elapses.

Switch trees to see the constant change from `b1` to `b0`. Both programs cost 27 under the [M12 rules](../protocol/LANGUAGE.md). The operator `eqb` compares the input bit with that constant. A match adds one to register `u`. Otherwise `u` resets to zero. The second update keeps the larger of the old `v` and the fresh `u`, labelled `new`. The final `v` is the score.

On machine 321 the starting word 86 goes to 171. Their longest runs of ones both equal 2. That exceeds the floor of 1, so the first claim requires a decrease and fails on this input. With the edited program the score of 86 is 1. The rule now requires the values at ticks 1 and 3 to agree. Both equal 171. The all-input verdict comes from the saved referee run.

![The capacity panel compares syntax counts with proposals completed on development controls.](capacity.png)

Run `CalibrationReview[]` and select one of the four typed search methods. **Per slot** is the number of finished proposals divided by the number of development slots, including unsuccessful slots. **Wins** counts slots with a full checked proof. The fixed search uses its own language and appears only in the table.

The panel shows the first calibration run. **GO** requires all four references to pass and at least one verified solution and one timeout across Reset and Inherit combined. **PAUSE** means a requirement failed. The [plan](../protocol/calibration.json) also requires clean audits and replay. It budgets shared Lean setup separately and samples one position per block of 100 supported probe failures for an independent check. A final partial block contributes a sample only if it reaches the selected position.

Here Reset and Inherit each solved all four controls. That yields **PAUSE** because the score leaves no room for improvement. Both start each control with empty libraries, so the experiment cannot measure reuse. Since timing can flip a result near the deadline, compare the first run with the [repeat using identical settings](../examples/timing-repeat/calibration.json) before interpreting differences. Neither run establishes superiority. The [background results](../examples/background.json) separately measure how often each proof producer succeeds on random development tables under fixed proposal lists.

**Exact count** opens the full integer. It counts syntactically distinct claims up to the selected cost, including claims with identical meanings. For a count of $N$ trees and $C>0$ completions across $S$ slots, the panel compares the observed pace with $\lceil NS/C\rceil$ slots. This optimistic estimate assumes no repeated or oversized proposals. It measures scale. It cannot estimate the probability of finding a proof.

Use a different local summary with

~~~wl
path = FileNameJoin[{NotebookDirectory[], "..", "examples", "calibration.json"}];
cal = ReadCalibration[path];
If[FailureQ[cal], cal, cal["demo"]["after"]["trace"]]
ProgramTrace[path]
CalibrationReview[path]
~~~

The reader accepts `oel.calibration.v1` up to 2 MiB. It checks the two demonstration trees as JSON data, recomputes their costs and every register value, and validates the four counts and five method totals. The display draws the tree from the data and evaluates the split at the illustrated seed. Submitted text stays inert. The reader does not regenerate the counts, benchmark the methods or recheck all-input proofs. Each panel has its own **Reload snapshot** button.

## Read the M13 results

![The discovery panel compares five methods on the same machine and shows a failure witness.](discovery.png)

Open section 5 or evaluate `DiscoveryReview[]`. The [discovery pass](../milestones/M13-rediscovery.md) asks whether some method can prove that every nonnegative input to one of the 19 machines eventually repeats. Each method gets one 20 CPU second slot per machine. The header totals cover the entire snapshot. The filters below them narrow the table and its details.

1. Keep **All** in both filters and inspect machine **315** at position **2**. Every method sees the same scanner. The typed methods share a search seed. Fixed uses a deterministic grid. **Grid ended** means it finished trying those options. **Timed out** means the slot reached its CPU limit. Both leave the question open.
2. Switch between **Random**, **Reset** and **Inherit**. **Started** includes unfinished proposals. **Finished** includes unsuccessful proposals. **Unsupported** covers missing translations and inconclusive procedures. **Refuted** requires a checked witness. The separate **Screened** count records probe rejections skipped by the timed checker. **Audited** counts selected probe failures that received an independent check in the slot. A late proof earns no credit.
3. Read each bar as a fraction of starts. The same tree can occur repeatedly. The signature combines the statement operation with its scores through the last probe tried. Different trees can share a signature or translate to the same claim. These counts overlap and cannot estimate CPU waste. Fixed supplies claims directly and has no program trees or probe signatures.
4. Try group **035010**. It contains 14031 and 1494. Compare their outcomes and, when present, the path that defeats one proposal. The reader recomputes every displayed transition from the machine code. A counterexample to a proposed measurement leaves other possible proofs open.
5. Open **CPU by phase, claim types and unsupported proposals**. Separate time spent on sampling and checking from time spent constructing new proposals. Compare unsupported predicates, helper definitions and other missing translations with cases where a producer received a claim and could not complete the proof. The count beyond the earlier weighted search range uses [the report’s parameter test](../discovery_report.py). A distinct claim in one slot may recur under another method.

Only Directed and Inherit carry helper libraries between scanners. **Incoming helper ID matches** counts proposals with at least one dependency whose version identifier matches a helper in the incoming library. The same helper might have arisen again locally. Establishing a benefit requires a separate replay without the helper. The inheritance comparison remains on hold.

**STOP** ends this configuration after 95 misses. **REVIEW** flags proof evidence, including a late proof. **INCOMPLETE** leaves unfinished work visible. The header counts distinct machines with in-time verified results.

To inspect the data from another Wolfram notebook, load the package and evaluate

~~~wl
pass = ReadDiscovery[];
If[FailureQ[pass], pass,
  CountsBy[pass["slots"], {#["method"], #["verdict"]} &]]
~~~

Both `ReadDiscovery[path]` and `DiscoveryReview[path]` accept a local `oel.discovery.v1` file of at most 2 MiB. Each uses the schedule beside the package. The reader checks scheduled identities and seeds, unique slots, counts, CPU limits, decision and witness traces. Proof and search replay remain with the Python driver. Select **Reload snapshot** to replace the display with current data or an error message.

## Read the M14 results

![M14 reader for 14252 at seed 19. The rank drops from 27 to 9 as the value rises from 19 to 45.](rediscovery.png)

Open section 8 or evaluate `RediscoveryReview[]`. Each of the four machines has a known proof that every orbit eventually repeats. This deterministic exercise checks whether the lab can generate and certify a proof from each scanner table. It measures no benefit from evolution or inherited programs.

Choose a machine to highlight its search record. **Attempts** counts the proposed binary ranks and priced transition structures considered, including those discarded on small examples. **Submitted** counts claims sent for proof generation. One transition structure can give multiple price proposals. **Seconds** shows elapsed time including checking within the search. The separate replay is excluded. **Unresolved** means this run produced no verified proof. **Missing** means the summary has no entry for that control.

Move the slider to try an input from 0 through 255. The machine and the generated reader each start at state zero and read bits from the low end. The reader stops at the highest one, with no high zero padding. The word for zero is empty. In the table below the trace, follow **0 → state** or **1 → state** for each input bit.

- A **binary** reader emits one bit per input bit. Interpret the emitted bits in low-first order as an integer rank. Compare the ranks at ticks 0 and 1. When the rank fails to fall, the machine must have the same value at the two ticks specified above the trace.
- A **priced** reader charges a positive amount per bit. Add the fee for the final state, including for the empty word. The total bounds the number of input bits and cannot increase across the displayed gap.

For example, choose **14252** and seed **19**. The value increases to 45 in one tick while its rank falls from 27 to 9. On **23649**, choose seed **1**. Its binary word has one bit. The reader charges 1 and ends in state 2, adding 2 more. The next input is 2, whose two bits also cost 3 including the fee.

To inspect a reader in another notebook, load the package and evaluate

~~~wl
run = ReadRediscovery[];
If[FailureQ[run], run,
  Lookup[#, {"machine", "verdict", "reader"}] & /@ run["results"]]
~~~

`ReadRediscovery[path]` and `RediscoveryReview[path]` read a local `oel.rediscovery.v1` snapshot. Keep its `m14` subdirectory beside the snapshot. The reader checks control identities, six rows, counts, reader parameters and each proof packet's SHA-256 digest. The 2 MiB limit applies per file. The panel computes a single orbit segment and its scores from the stored reader. The independent referee checks the universal claim. Use **Reload snapshot** to inspect a replacement.

## M15 proof history inspector

The [comparison](../milestones/M15-13814.md) asks whether any starting phase and finite word can allow infinitely many block removals. Ticks can separate removals by any finite time, including zero. A run wins only with a complete, independently checked proof excluding such a path. Intermediate claims can guide further search. The [protocol](../protocol/m15.json) supplies the proof that reduces the public goal to a finite set of price inequalities. The producer has to find a price table. A win does not demonstrate discovery of the whole argument from the six rows.

**Try evolution on presentations 0 and 2.** Both runs checked 18 intermediate claims. On presentation 0, choose **Last**. Record 27 is the proof from Lean. Click premise 26 to see the preceding finite graph proposal, then **Reveal later uses** to bring the proof alongside it. Open the deletion run to see what happened without that reader. Presentation 2 reached guidance level 5 and produced 16,451 candidate tables without closing the goal. Neither a high guidance level nor the number of tables determines a win.

1. In [M15Procedures.nb](M15Procedures.nb), choose **Complete proof**, **CPU seconds**, **Attempts** or **Checked claims**. Columns 0 through 7 are paired presentations of one known problem. A dash in the proof view means the method did not close the goal. The right column always counts complete proofs. The first CPU total covers the 32 main slots, each capped at 120 CPU seconds. The second includes the separate deletion runs.
2. Click a cell to compare evolution, fresh random programs, directed construction and the informed deterministic control. The selected run shows its status and totals. Changing the metric keeps the selection. Open **Attempt outcomes and calls to earlier helpers** to compare the number of duplicate or rejected proposals with the number of promising proposals. The best guidance level affects which programs get retried. It is separate from the proof verdict.
3. On a win, open **Check the 120 signed inequalities**. The notebook independently rebuilds [the finite transition rule](../../lean/SmallMachine13814Frame.lean#L21-L25) and checks the saved prices on all 120 admissible rows. Each price compensates for the change in height. When the height falls from a multiple of ten, the new table index ends in nine, but the change in height is still −1. Move the slider to see the calculation for one row. This check covers [the price inequalities](../../lean/M15Price.lean), while the full proof requires the verified link between the scanner and those rows.
4. Move through the highlights in **P**, the saved proof history. The slider indexes recorded highlights. Proposal numbers show where they occurred in the search. Click a numbered premise to inspect it. **Reveal later uses** adds links to subsequent records that cite the selected step. Linkage shows a recorded dependency. On an evolutionary win, open **Deletion run for this presentation** to inspect the result of withholding the winning reader and starting again. A failed rerun cannot establish logical necessity.
5. In the separate teaching panel, check **Reveal reference**. At **159485** the base and two further removals occur at tick zero. With **Move cut**, the defect count changes from 3 to 2 to 2. With **Keep cut fixed**, the remainder above the base stays at 4983 at all three events. At **73737**, the moving remainder sizes at ticks 0, 12, 17 and 22 are 12, 17, 15 and 13 bits. This disproves strict width descent after three removals.
6. Select **G** to inspect the scanner and block tables, **B** to follow the bits through one hypothetical tick at the selected cut and **O** to inspect the orbit events. The notebook reconstructs these examples directly from the six base-six digits of 13814 and the [phase and block rules](../../notes/13814-synchronization.md#how-to-recognize-a-permanent-block). They are separate from the search records and establish only the displayed finite examples.

After loading the package, the following calls also work in a separate notebook.

~~~wl
report = ReadM15[];
If[FailureQ[report], report,
  CountsBy[report["runs"], {#["method"], #["success"]} &]]
M15Review[]
M15Reference[]
~~~

`ReadM15[path]` and `M15Review[path]` accept a local `oel.m15.v3` report of up to 16 MiB. The reader checks the roster, paired observation digests, CPU limits, attempt totals, outcome flags, prices on winning slots, deletion masks, unique record IDs and links to earlier records in the same slot. It never evaluates proposal text. **Reload snapshot** replaces the panel with fresh results or a read error. The notebook cannot authenticate the file, verify proofs or run a population. Use the experiment driver for independent replay.

To check the reader, notebook inputs, comparison buttons, record links and reference examples from this directory, run `WolframKernel -noinit -script test-m15.wls`. Add `--fixture-only` to test the interface before any report exists.

## Planned integration

The notebook reads saved records. Each view can be delivered independently of the milestone's mathematical checks. A display problem never changes a verdict or prevents the command-line experiment from proceeding.

| Deliver with | Mathematica interaction | Independent check |
|---|---|---|
| Delayed reuse, on hold | Review anonymous helpers, export nominations and later inspect replay lineages. | Physically separate nomination inputs from later outcomes. |
| [Earlier M15 · Run-length laws, on hold](../milestones/M15-run-laws.md) | Vary both run lengths, step through the changing word and inspect the archived premises of a second application. | Recompute integer ticks, test each guard separately and verify the snapshot links. |
| Original language comparison, on hold | Compare the four combinations of language version and inheritance. | Use identical task keys and flag missing partners. |
| M16 | Inspect the released family split and gain over baseline. | Display only published groups. Never query a sealed store. |
| M17 | Follow one failed prediction into a new feature and a checked result. | Relate every score to the precise model and training split. |
| M18 | Refresh a local campaign snapshot and open a lineage report. | Show snapshot age, run identity, missing work and audit status. |

### M15 inspector design

**Earlier run-length design, on hold.** Load a versioned read-only summary with a small local set of linked proof records. Compare the [three producers](../milestones/M15-run-laws.md#the-busy-beaver-producer) by cost and checked coverage. For the Busy Beaver example, highlight ticks 1, 7 and 13 from 16,383 on a timeline. Keep the intervening visits visible. Plot the three pairs of outside lengths on the grid so the reader can see that they lie on a single diagonal.

Show the source of each proposal, sampled pairs, exact verdict, fraction of the displayed grid covered and the separate all-length coverage result. Let the reader choose a law and move each length independently, including outside its guard. Keep low bits on the left. Label tick zero and show temporary extra zeros during the passage.

At 383, show the six-tick prediction and actual result of 509. Explain why the second application is unavailable there. At lengths 13 and 1, show both valid uses, the two checks of the guard and the archived evidence each cites. Allow actual simulation outside a guard while suppressing the prediction. Selecting the two complementary high-run classes should illustrate how their coverage combines. The notebook displays universal verdicts from replay and independently checks concrete examples. Test the boundaries, a missing dependency and a corrupt digest headlessly and verify the panel in the front end before release.

### Why the original planner is historical

Machine 25902 admits a zero-run argument like 321 and a zero-mask argument like 17262. That overlap undermines the old division into three proof families. The revised design retains all four public examples as regression checks.

![The superseded planner shows the old 240-slot example.](trial.png)

## Exchange rules for implementation

- Follow the [earlier trace conventions](../../orbit-lab/wolfram/README.md#trace-format). Use versioned JSON and explicit field allowlists. Encode arbitrary-precision integers as canonical decimal strings. Validate digits before conversion. Represent signed values unambiguously. Keep structural counts and indices bounded. Tick zero is the initial state.
- Distinguish absent data, timeout, unsupported claim, refutation, unverified observation and checked result. Refuse malformed records, unknown versions, mismatched run IDs and incomplete snapshots. Display a clear error without leaving stale results on screen.
- Use separate read-only snapshots for public examples, development results, nomination inputs and released outcomes. An anonymous input contains no outcomes, absolute paths or source identifiers. Export a nomination as a new record. Never overwrite a frozen run.
- Keep submitted code inert. Do not evaluate program text or imported expressions in the kernel. Use an argument list, explicit working directory and checked exit status for any future driver integration. Long jobs run outside the front end. The notebook can reload local snapshots without an SSH connection.
- Every view needs a portable example and headless regression tests. The [project workflow](../../.github/workflows/orbit-evolution-lab.yml) covers the command-line checks. Record local Wolfram tests separately.

## Rebuild and test

From this directory on the Mac Studio run

~~~sh
kernel=/Applications/Wolfram.app/Contents/MacOS/WolframKernel
"$kernel" -noinit -noprompt -script build.wls
"$kernel" -noinit -noprompt -script test.wls
"$kernel" -noinit -noprompt -script test.wls --frontend
~~~

[build.wls](build.wls) generates the notebook. [test.wls](test.wls) loads the saved input cells, exercises the example navigation buttons, independently decodes the six base-six digits of each table and checks the reference traces and measurements. It checks the bundled review, every displayed case, malformed inputs, the projection example, all 12 schedules and three budgets. It also checks every prefix of both M12 register traces, each edited tree, the single-input claim test and all reference and method selections. The tests independently recompute description costs, cumulative syntax counts, method totals and the calibration decision from the [reference trees](../examples/references.json), [counts by type and cost](../examples/counts.json), [slot records](../examples/slots.json) and [plan](../protocol/calibration.json).

For M13 the tests reconcile the slots with the schedule, recalculate witness paths and exercise each combination of group and outcome. They reject inconsistent verdicts and distinguish late candidates, incomplete runs and in-time wins.

For M14 the tests recompute reader scores and check the displayed comparison for all 256 selectable seeds on each verified control. They also exercise damaged packet links, inconsistent rows and missing results.

The optional front-end check renders nine views. Add `--rediscovery-preview` to `--frontend` to regenerate `rediscovery.png` or `--discovery-preview` for `discovery.png`. Use `--calibration-preview` for `trace.png` and `capacity.png`, `--trial-preview` for `trial.png` or `--review-preview` for `review.png`. Adding `--preview` writes numbered previews beside the script. Image 1 supplies `preview.png`.

Verified with Wolfram 15.0.1 on Apple silicon, including a rebuild from a path containing spaces. Rendering and programmatic control checks do not exercise live mouse interaction.
