# Orbit Lab in Wolfram Notebooks

Open **[OrbitLab.nb](OrbitLab.nb)** in Wolfram Desktop or Mathematica. Keep the entire `wolfram/` directory together, including [OrbitLab.wl](OrbitLab.wl), the [observers](observers/) and [witnesses](witnesses/) directories, [historical.json](historical.json), [3729.export.json](3729.export.json) and [3729-a.trace.json](3729-a.trace.json). Choose **Evaluation → Evaluate Notebook**. The first explorer, **[Open a saved pair](#open-a-saved-pair)**, **[Browse the historical replay](#browse-the-historical-replay)**, **[Explore observer measurements](#explore-observer-measurements)** and **[Inspect a witness](#inspect-a-witness)** work offline. **Run a Python rule**, **[Analyze a run](#analyze-a-run)** and **[Compare neighboring rules](#compare-neighboring-rules)** use the driver in the parent directory.

![Orbit explorer showing the moving six-bit block from 504](preview.png)

## Interactive controls

- **Rule** selects a reference machine and restores its example seed. Type a nonnegative decimal seed and press Return. **Reset** restores that rule’s seed and 96 steps.
- **Steps** sets the number of updates. Tick zero always shows the starting value. The slider, arrows and Start and End buttons select a tick within the computed trace.
- The orange point in the line chart and the outlined row in the bit chart refer to the same tick. The chart measures binary length, with zero displayed as a single zero bit. The status compares the current value to the seed. It makes no claim about eventual behavior.
- Read the rows downwards. In **Low bits**, bit zero is on the right. **High bits** aligns the window to the largest binary length among the visible rows. Up to 32 positions are shown. The full number and saved states remain exact.
- **Save trace** exports every computed state, including the seed. Evaluate the **Open trace** button cell under *Read a saved trace* to load another file. Choose a new filename if you want to retain an earlier export.

Try [3729](../../notes/orbit-feedback-design.md#why-504-doubles-forever) at 504, 15043 at 1,466 and 5638 at 1,008. They illustrate a moving block of ones, a period-eight cycle and a descent at tick 86. The other choices are 3729 B, shortcut Collatz and 3533. See the [controls](../CONTROLS.md) for their definitions.

## Run a Python rule

Keep the full `orbit-lab/` directory together. Select any of the six examples to load its [rule file](../README.md#rule-format) and sample seed, or click **Choose rule…** to open your own file. Enter a nonnegative seed and step count, then click **Run Python**. Change either field and rerun to refresh the result. Moving the slider uses the existing states. **Save trace** writes a portable trace, distinct from the rule that produced it.

The notebook defaults to at most **4,096 steps** and **8,192 bits per state**, including the seed. The notebook rejects an excessive step count or seed before starting Python. If a later state grows too large, the driver stops and the notebook displays a failure. These limits apply to the Python runner. They do not bound the time required to evaluate an arbitrary rule.

The **Check Python against Wolfram** cell compares every state of a fresh 96-step run from 504 to the saved trace. A match returns `True`. Without Python, the check displays a failure and the local explorer and saved trace remain available.

## Analyze a run

Click **Analyze** with the defaults. Rule 5638 starts at 1,008. Does it fall strictly below 1,008 by tick 64, including that tick? **No.** The horizon of 96 allows a longer look. The first descent occurs at tick 86 and the run stops there.

The answer stays visible as you move between ticks. **YES** is teal, **NO** is amber and **UNKNOWN** is muted gray. Use **Choose rule…** to load either member of the [five historical pairs](../CONTROLS.md#original-paired-rules), including 16813. Set the seed explicitly when opening a file.

![The analysis panel shows the missed deadline at tick 64 and the first descent at tick 86](analysis-preview.png)

- Click **Deadline 64** to see 16,470,176,169,984. Click **Descent 86** to see zero. The dashed line marks the deadline when the orange cursor is elsewhere. Moving the cursor leaves the answer unchanged.
- Select **15043** and rerun. **Entry 0** and **Repeat 8** both show 1,466. The exact repeat certifies a cycle without descent even though the run stopped before tick 64.
- Select **3729 A**, set **Bit limit** to 10 and rerun. **Cutoff 2** shows 2,016, the first state wider than 10 bits. The answer for tick 64 is **unknown**. Change **Deadline** to 1 or 2 and rerun. The same cutoff leaves a definite **no** because both ticks were observed.

The horizon must be at least the deadline. An observed event can end the run early. The view only offers jumps to recorded ticks. **Save trace** exports the seed through the stopping state, including an over-budget value or repeated state. The [trace file](#trace-format) contains only the rule label and these states. Keep the analysis report separately if you need the deadline, limits or reason for stopping.

Use `OrbitAnalyzer[]` in another notebook after loading the package. To keep the report for further calculations, evaluate

~~~wl
report = RunOrbitAnalysis["examples/5638.json", 1008, 64, "Horizon" -> 96];
If[FailureQ[report], report, OrbitAnalysisView[report]]
~~~

`report["Answer"]` is `"yes"`, `"no"` or `"unknown"`. Inspect `report["StopReason"]`, `report["Ticks"]` and `report["Witness"]` for the event. The witness is `None` at a bit limit or horizon. A descent or repetition supplies `"Kind"`, `"Tick"` and `"Value"`. A repetition also supplies `"EntryTick"` and `"Period"`. `report["Trace"]` works with `OrbitFrame`, `OrbitView` and `ExportOrbitTrace`.

`RunOrbitAnalysis` defaults the horizon to the deadline. Both it and `OrbitAnalyzer` accept `"PythonExecutable"`, `"MaxSteps"` and `"MaxBits"` with the same defaults as the trace runner. The panel lets you choose a smaller bit limit. An over-budget seed stops the analysis at tick zero. Invalid inputs and driver errors return a Wolfram `Failure`.

## Compare neighboring rules

Click **Compare** with the defaults. Pair 3729 differs at one operator, from XOR to addition. The location `expr[1][2][0]` uses zero-based indices into the original JSON tree. Each rule has 32 ticks to fall strictly below each starting value from 2 through 511. A misses the deadline only at **504**. B passes for all 510 seeds.

![Pair 3729 at tick 1. A reaches 1008 and B reaches zero. Every later row in B is marked no state.](comparison-preview.png)

- Click **8 bits** and **Compare**. The exclusive cutoff is 256, so both rules pass. Switch back to **9 bits** and rerun. Seed 504 is the smallest miss because the driver checked every smaller start in the range.
- **Focus seed** selects which two traces to play. Leave it blank to use the earliest observed miss on either side, then the earliest unresolved seed if there are no misses, then 2 if both rules pass. Pair and cutoff presets clear the focus. Click **Compare** after changing settings.
- The tick slider, arrows and jump buttons move both cursors. For seed 504, B measures zero at tick 1, then stops. Each subsequent row says **no state**. Click **End**, then **High bits** to see the moving block in A. Both views show the same rows and up to 20 identical bit positions, aligned to the widest visible value in either trace.
- Select **3533**, enter cutoff 8, deadline 2, horizon 2 and bit limit 3. A misses at 4, but seed 3 is unresolved. The panel reports the first observed miss and leaves the minimum unknown. A single miss proves **FAIL** for the finite test. **PASS** requires every seed to descend by the deadline. An **UNKNOWN** rule makes the comparison inconclusive.

Use `OrbitComparer[]` for the five historical pairs. To compare any two neighboring rule files, supply their paths directly.

~~~wl
r = RunOrbitComparison["examples/3729-a.json", "examples/3729-b.json", 512, 32,
  "Horizon" -> 32, "FocusSeed" -> 504];
If[FailureQ[r], r, OrbitComparisonView[r]]
~~~

`r["Outcome"]` records the result and `r["Pair"]["edit"]` describes the edit. The original driver summaries `r["Parent"]` and `r["Child"]` keep the `"misses"` and `"unknowns"` lists, including evidence for seeds outside the focus. For instance, `r["Parent"]["minimum_failure"]` is the string `"504"`. Use `OrbitAnalysisView[r["Focus"]["Parent"]]` to inspect or export one focused trace. The parent is the first file supplied. The historical A and B labels do not establish ancestry.

`r["SameValuesBelow"]` gives the exclusive bound on inputs checked from zero where the rules agree after one step. For 3729, `r["FirstDifferentInput"]` is 3. A sends 3 to 2 and B sends it to 0, so both still descend. If no difference was seen, this field is `None`. Check the bound before assuming full coverage, since a bit limit or zero horizon can shorten the check. Orbits can also leave the range of agreement.

The notebook defaults to a maximum exclusive cutoff of 4,096, a maximum horizon of 4,096 and a bit limit of 8,192. Both functions accept `"MaxCutoff"`, `"MaxSteps"`, `"MaxBits"` and `"PythonExecutable"`. The horizon defaults to the deadline in `RunOrbitComparison`. A focus seed must be at least 2 and strictly below the cutoff. The comparison runs once per click. Playback uses the two recorded prefixes.

## Open a saved pair

Click **Open example** or use **Choose export…** to open another [portable pair](../milestones/M04-replay.md). This reads a single JSON file. You can take the notebook, package and example files to a computer without the original rule files, Python or the SQLite database.

![Saved pair 3729 showing A’s 105-bit state at tick 96 and B’s earlier stop at tick 1](export-preview.png)

The header shows the zero-based proposal index, rule source, smaller test and hit decision. The panel starts at the last observed tick with **High bits** selected. In the example both rules pass below 256. At the larger cutoff only B passes.

- **Start** shows both rules at 504. **Descent 1** shows B reaching zero. Its later rows contain no measured states.
- **Deadline 32** shows the tick that determines the answer. **Horizon 96** shows A’s last recorded value, exactly $504 \times 2^{96}$. Viewing more ticks leaves the original deadline in force.

Two optional [run settings](../RUNS.md) change what an export contains.

- **Evidence limit per list** gives the maximum number of misses and unknowns saved separately for each rule. The totals count every tested seed. The focused traces are always available, even when the selected seed falls outside the saved lists.
- **BASELINE ONLY** means at least one rule failed the smaller test and the driver skipped the larger one. The viewer shows the range actually tested. For example, with a small cutoff of 512, a requested cutoff of 4,096 and early rejection enabled, 3729 A fails at 504. The panel shows seeds 2 through 511. A small test with only unresolved starts and passes still proceeds to the larger range.

After loading the package, use `OrbitExportViewer[]` to open the same controls or read an export directly.

~~~wl
record = ImportOrbitExport[FileNameJoin[{NotebookDirectory[], "3729.export.json"}]];
If[FailureQ[record], record, OrbitComparisonView[record["Comparison"]]]
~~~

~~~wl
{record["Index"], record["Baseline"]["outcome"], record["Hit"]}
record["Manifest"]["budgets"]
Lookup[record["Comparison"], {"Cutoff", "BaselineOnly", "EvidenceLimit"}]
OrbitAnalysisView[record["Comparison"]["Focus"]["Child"]]
~~~

`ImportOrbitExport` checks the file format, manifest budgets, test outcomes and focused stop events against the recorded evidence. It returns `Failure` on inconsistent data. The viewer never evaluates rule expressions. To verify the checksum and independently recompute the result, run `python3 -B -m orbitlab replay wolfram/3729.export.json` from `orbit-lab/`.

## Browse the historical replay

Click **Open history**, choose **Follow-up** under **Filter**, then select **3729** under **Pair**. The [portable summary](historical.json) contains both focused traces for every saved pair. No population generation, Python process or database is needed.

![Historical pair 3729 at tick 1, with parent B at zero and child A at 1,008](history-preview.png)

The [historical experiment](../CONTROLS.md#historical-replay) kept the first occurrence of each eligible pair. Its **pair** and **proposal** numbers both start at one. Pair 3729 came from proposal 25,823. The original edit changed addition to XOR, so B appears on the left as the parent and A on the right as the child. Both passed below 256. At the larger cutoff, **504** is the first seed on which A misses the deadline. Click **Start**, **Descent 1** and **Deadline 32** to compare the two orbits.

- **All saved** shows the 80 hits and two false positives among 20,000 eligible pairs. Each hit has exactly one passing rule on seeds from 2 through 4,095. The quick screen found just one hit among the first 128 pairs, below the eight required to continue.
- **Flagged hits** and **Missed hits** divide the hits by whether the 24 probe seeds identified the split. For the two **False positives**, the probes found a miss on only one side and the larger test found misses on both.
- **Missed and still split at 64** keeps 16 of 21 misses by the probes. **Follow-up** removes pairs where a failing seed is itself fixed. The remaining nine include two delayed descents, five cases with cycles and two with separate growth arguments. The follow-up label above playback describes the longer check. The traces below it retain the original 32-tick horizon.

For example, pair 3729 reached the 4,000-bit limit in the longer check at tick 3,992. The [argument for seed 504](../../notes/orbit-feedback-design.md#why-504-doubles-forever) establishes growth. Crossing a bit limit alone leaves the long-term behavior unresolved.

Use **Choose summary…** for a new quick or full replay saved with `--output`. A quick summary contains only pair 24, so several filters have no matches. To open the same viewer in another notebook, call `OrbitHistoryViewer[]` after loading the package. To inspect the data directly, evaluate

~~~wl
history = ImportOrbitHistory[FileNameJoin[{NotebookDirectory[], "historical.json"}]];
history["Quick"]
missed = Select[history["Pairs"], !#["Flagged"] &];
Keys[missed]
missed[3729]["Followup"]
OrbitComparisonView[missed[3729]["Comparison"]]
~~~

`ImportOrbitHistory` checks the profile, ordering, filter counts, focused traces and follow-up summaries for consistency. It returns `Failure` on invalid input. The file supplies data only. Use the [Python replay](../milestones/M05-baseline.md) to regenerate the population and compare it with the historical scripts.

## Explore observer measurements

Choose **Small orbits** to read [small.json](observers/small.json). Each point represents one member of a pair, measured on 64 starts below 256. Expand **Charged starts** to see them. **Larger probes** opens [probes.json](observers/probes.json) with a separate allowance of 24 starts from 256 through 4,095. Each start has 32 updates, including any states after a descent or repeat.

![A selected small-orbit point shows 56 changed outputs among 77 one-bit flips. The trace from 220 peaks at 155 bits and then reaches zero.](observer-preview.png)

1. The gallery opens on a member with the largest peak on the page. Under **Small orbits**, the left member of case `f1ad1a34caeb5a2b` reaches 155 bits at tick 23 from seed 220. Step forward once. The state is zero. Only the starts were restricted to eight bits.
2. Switch to **Right**. The maximum first descent changes from 26 to 3, giving the pair a score of 23. **Mean first descent** displays the sum of successful descent times divided by the number of successes. A **Max descent** of 33 means at least one start missed the deadline.
3. Change either axis and click a point. Each trace is the first charged start that reaches that member’s peak bit length. Click a tied point again to cycle through its members, or use **Case** and **Left** or **Right** to reach any member directly.
4. Compare the denominators. **Descended** and **Repeated** count starts and can overlap. **Merged pairs** counts unordered pairs of starts with equal states at tick 32. **Changes at tick 1** counts pairs of starts differing in exactly one bit that have different first outputs. There are 77 such input pairs in the small panel and 23 among the probes.

Each bundled gallery includes 32 randomly ordered cases and 32 additional high scorers for its own policy. These samples illustrate the scores and cannot estimate their prevalence. Each panel reads only its own file. The blind importer checks the exact fields, ordered seed list, score and selected trace against the summary. It rejects labels, source details and uncharged starts. Recomputing the full statistics requires all the histories in the Python driver.

### Review outcomes after scoring

Click **Show outcomes** in the separate panel to open [outcomes.json](observers/outcomes.json). Match the 16-character case ID from the blind view. This panel shows the historical pair number, actual parent side, edit, family identifier and hit status. The last two columns give the selected case’s score and rank. The rest of the table describes all 20,000 development pairs.

Read the **Top 20 hits** and **Top 1%** cells as **saved hits / expected hits**. The first number uses the saved ordering. The second averages over all ways to break score ties uniformly. For example, Source shows **0 / 1.67** in the top 20 because 11 of the 132 tied leaders are hits. The top 1% rounds up to 200 places in the full run or two in the quick run. **AUC** measures how often a hit outscores a non-hit, with half credit for ties. A dash means the statistic is undefined or inapplicable. The random row uses a uniform order for expectations, including AUC 0.5 when both classes occur.

The larger probes flagged 59 hits and two false positives. Ten of the 21 hits they missed appeared in the first 100 places of the saved small-orbit ranking. These cases informed the design. See the [development report](../OBSERVERS.md) for the limits of that comparison.

To open another run, choose **Choose observations…** for `small.json` or `probes.json` and **Choose outcomes…** for `outcomes.json`. The full files page through 64 cases at a time. The `gallery/` subdirectory contains smaller samples. After loading the package you can also call `OrbitObserver[]` and `OrbitOutcomes[]` or inspect a single blind trace directly.

~~~wl
folder = FileNameJoin[{NotebookDirectory[], "observers"}];
observed = ImportOrbitObservations[FileNameJoin[{folder, "small.json"}]];
member = observed["Pairs"]["f1ad1a34caeb5a2b"]["Sides"][[1]];
member["Summary"]
OrbitView[member["Trace"], 23]
~~~

Use `ImportOrbitOutcomes[FileNameJoin[{folder, "outcomes.json"}]]` only after examining the observations. Its `"Overall"` key holds full-pool statistics and `"Pairs"` contains the saved cases indexed by ID. The reader checks both cuts against the available ranks and recomputes expected hits and AUC for every method in a complete file. A gallery has enough information to recompute these statistics for source and random only. Earlier v1 files without the new statistics still open with their original columns.

## Inspect a witness

Under **Inspect a witness**, click **Open witness** with 15043 selected. The rule on the first row of the trace starts at 1,466. Tick 7 reaches 187,735 and the next step returns to 1,466. All eight preceding states are distinct and none falls below the seed. The same cycle repeats indefinitely.

![Static report for the period-eight witness, with the original shift edit and all nine states](witness-preview.png)

The sweep table refers to **all seeds from 2 through 4,095**. A number after *Miss* gives the earliest failure at that deadline. The chart and binary table below it refer to **one seed and one rule**. The original edit runs from parent to child. In a `parity` tree the odd branch comes first. Read the binary strings from most to least significant bit. The witness chart uses a bit length of zero for the integer 0 and prints it as `0`. An ellipsis omits middle digits only for display.

- Choose **16813** and click **Open witness**. In the **Trace** menu compare A at 561 and 4,009. The first descends at tick 33. The second misses the 64-tick deadline and descends at tick 78. For **5638**, the first descent comes at tick 86.
- Open **3729** or **3533**. Both cross the width limit. Below the chart, **Read source** links to the separate argument for that exact seed. Python checks the bit conditions for doubling in 3729 and for extending the run of ones by four in 3533. An earlier [3533 record](https://github.com/smangano/numlogic/blob/d8ca1e9/orbit-lab/wolfram/witnesses/3533.json) still shows **Written growing-block argument** without a checker. A record exported with `--no-proof` retains the same numerical evidence and omits the argument.
- For any of the 82 retained pairs, copy the `python3` command from **Browse the historical replay**. Run it from `orbit-lab/` with a fresh output directory. Click **Choose witness…** to open the resulting `witness.json`. These files contain source and outcomes and belong outside the blind observer panels.

To print a fixed report without controls, run these cells in the example notebook. The first trace that misses the original deadline is selected by default. A second argument selects a one-based index in `r["Traces"]`, ordered by seed with the parent first.

~~~wl
r = ImportOrbitWitness[FileNameJoin[{NotebookDirectory[], "witnesses", "16813.json"}]];
OrbitWitnessView[r, 4]
r["Traces"][[4]]["Trace"]["States"][[79]]
~~~

The last line gives 1,447. Tick zero occupies position one. Each entry in `r["Traces"]` also works with `OrbitAnalysisView` for playback.

**What the reader checks.** It trusts the bundled [M05 history](historical.json) for the original rules, edit and 32-tick minima. It recomputes the 64- and 1,000-tick searches beginning at the preceding first miss. Every earlier seed has already passed. It independently reconstructs each trajectory, including the steps omitted between checkpoints, and compares ticks, decimal and binary digits, first events and periods. Only the bundled arithmetic trees are used. File text and replay commands never run as code.

The Wolfram reader compares growth arguments with the trusted local [examples](witnesses/) and M05 citations. It also recognizes the exact text of the earlier 3533 argument. The chart displays the evidence level in the file. It does not run Python or establish the unbounded claims independently.

For an independent check from an exported directory, run `python3 -I check_witness.py witness.json`. For a strict comparison with the current generator, including the original inputs and proof text, run `python3 -B -m orbitlab explain --verify FILE` from `orbit-lab/` with the path to the record. The [witness guide](../WITNESSES.md) explains the scope of each check.

## Choose a proof search

Keep [ProofSelection.wl](ProofSelection.wl) next to [OrbitLab.wl](OrbitLab.wl). Both panels in this section run offline. Neither calls a model service, Python or Lean.

![Scanners 315 and 321 emit 32 and 42 from seed 21, followed by exact traces for the same seed](scan-preview.png)

**Compare the scanners.** In `OrbitScanPair[]`, move the width slider from 3 through 8 bits. Decreasing the width keeps only the low bits of the seed. The slider affects the initial input. Later states can grow freely.

* **B** shows one circuit width. Read the columns from right to left. Each scanner reads the seed, then two zero bits. They take the same state transitions and differ only in the emission for state 0 reading a 1. Both discard the rightmost emission. At seed 21, the other changed bits give outputs 32 and 42.
* **G** inserts a new high bit before the two zeros. With that bit clear, both outputs keep their original values. At width 5 compare seeds 21 and 53, then 5 and 37. The new bit changes the outputs only for the second pair.
* **O** follows the original seed for 16 ticks. Move the tick slider to read each exact value in decimal and binary. The [all-input proofs](../../notes/315-321-review.md) are a separate question.

**Read a local M10 run.** In `OrbitProofViewer[]` click **Open M10 example** for the [bundled development data](proofs/) or **Choose run…** for your own [M10 run](../PROOF-SELECTION.md). Initially only `predictions.json` is read. Each view scores corrected length (C) and weighted words (P) separately and recommends which to try first. The scores need not sum to one. A controls run can have no predictions.

Click **Reveal outcomes** to read `report.json`. Choose **C only**, **P only**, **Both** or **Neither** to filter the scanner menu. Try 21164 and 39633 to see two misses by GO. The counts still cover the whole report. A family can contribute to more than one column through different scanners. Timeouts count individual attempts. **First hits** counts proofs returned by the first method tried. **Proved** includes successful fallbacks. Each replay shares one CPU allowance across searches. A miss leaves the mathematical question undecided by that attempt.

~~~wl
pair = OrbitScanPair[5, 21];
pair[315]["Emissions"]
pair[321]["Trace"]["States"]
folder = FileNameJoin[{NotebookDirectory[], "proofs"}];
scores = ImportOrbitPredictions[FileNameJoin[{folder, "predictions.json"}]];
scores[First[Keys[scores]]]["Views"]
~~~

Read the report separately after looking at the scores.

~~~wl
report = ImportOrbitProofReport[FileNameJoin[{folder, "report.json"}]];
report["Overlap"]
report["Policies"]["GBO"]
~~~

The viewer checks matching codes, families and partitions, and recomputes overlap from recorded statuses. It does not verify proof artifacts or repeat the measured searches.

## Use the package in another notebook

Evaluate the load cell separately. The example assumes the notebook is beside the package. In a different folder supply the package’s absolute path.

~~~wl
Get[FileNameJoin[{NotebookDirectory[], "OrbitLab.wl"}]]
~~~

~~~wl
OrbitExplorer[]
~~~

Use the same driver panel in another notebook with `OrbitRunner[]`. To request values directly, evaluate

~~~wl
result = RunOrbitTrace["examples/3729-a.json", 504, 96];
If[FailureQ[result], result, OrbitView[result, 6]]
~~~

The package runs `python3` with an argument list, using the parent of the package directory as its working directory. Relative rule paths start there. Absolute paths work too. A failed process returns a Wolfram `Failure` with the exit code and standard error when available. If the front end cannot find Python, pass an absolute executable path to either call.

~~~wl
OrbitRunner["PythonExecutable" -> "/usr/bin/python3"]
RunOrbitTrace["examples/shortcut.json", 3, 4, "PythonExecutable" -> "/usr/bin/python3"]
~~~

Both calls accept `"MaxSteps"` (a nonnegative integer) and `"MaxBits"` (a positive integer). Limits are inclusive. The second example below returns a failure when tick one reaches 1,008, which needs ten bits.

~~~wl
OrbitRunner["MaxSteps" -> 128, "MaxBits" -> 512]
RunOrbitTrace["examples/3729-a.json", 504, 1, "MaxBits" -> 9]
~~~

Use your own Wolfram function or an existing list of orbit values. The step function runs locally. A file supplies only a label and numbers.

~~~wl
myStep[x_] := If[EvenQ[x], Quotient[x, 2], Quotient[3 x + 1, 2]]
tr = OrbitTrace["Shortcut Collatz", myStep, 27, 96];
OrbitView[tr, 59]
~~~

~~~wl
OrbitFrame[tr, 59, "Low"]
ListLinePlot[Max[1, IntegerLength[#, 2]] & /@ tr["States"], DataRange -> {0, 96}]
~~~

~~~wl
small = OrbitTrace["A short example", {504, 1008, 2016, 4032}];
path = FileNameJoin[{$TemporaryDirectory, "orbit-lab-example.json"}];
ExportOrbitTrace[path, small];
ImportOrbitTrace[path] === small
~~~

## Trace format

A version 1 trace is one UTF-8 JSON object. This is the interface between the notebook and the [M01 driver](../milestones/M01-trace.md).

~~~json
{
  "format": "orbit-lab.trace.v1",
  "rule": "Pair 3729 A",
  "states": ["504", "1008", "2016", "4032"]
}
~~~

The rule is a nonempty display label. The states are a nonempty list of canonical unsigned base-ten strings, using `"0"` for zero. The first value is the seed. Each following state is one tick later. A trace of length one has zero updates. Numeric JSON states, signs, whitespace, leading zeros and unknown versions are rejected. The importer uses digit conversion and never evaluates file contents as Wolfram code. Invalid traces return `Failure`. Within Wolfram, `"Rule"` and `"States"` are the keys of an association, and each state is an exact integer.

This file captures observed values. A [saved pair](#open-a-saved-pair) embeds two such traces alongside the rules, manifest and event records. The [historical summary](#browse-the-historical-replay) stores two traces for each retained pair.

## Maintenance

Edit [build.wls](build.wls) for notebook text or cells and [OrbitLab.wl](OrbitLab.wl) for the interface. Rebuilding replaces the generated notebook and sample, so save personal work in a separate notebook. From this directory on a Mac with Wolfram installed, run

~~~sh
kernel=/Applications/Wolfram.app/Contents/MacOS/WolframKernel
"$kernel" -noinit -noprompt -script build.wls
"$kernel" -noinit -noprompt -script test-analysis.wls
"$kernel" -noinit -noprompt -script test.wls
"$kernel" -noinit -noprompt -script test.wls --driver
"$kernel" -noinit -noprompt -script test.wls --driver --frontend --preview
~~~

[GitHub Actions](../../.github/workflows/orbit-lab.yml) runs [test-analysis.wls](test-analysis.wls) under Mathics3 in an isolated job. It loads the actual `validAnalysis` definition from the package and tries all three answers against each report, including inconsistent reports that should accept none. Mathics3 is only a CI dependency. The native Wolfram checks below cover the notebook interface, Python bridge and rendering.

The default tests evaluate the standalone cells in order, substituting this directory for `NotebookDirectory[]`. They exercise the six examples, exact large integers, chart construction, shared bit windows, missing states, invalid reports and jump buttons. They open the bundled exports offline, select pair 3729 through the history filters and check that inconsistent exports are rejected. Add `--driver` to evaluate the Python check cell and saved button actions, compare all 97 states of each example with Wolfram, and check the four stop reasons, five historical pairs and three shift rules. These tests also open compact and baseline-only exports after removing their temporary databases and import a fresh quick replay. The quick replay requires the original scripts in the repository.

The observer tests execute the point-selection callback, cycle through ties, check the stored plot coordinates and reject malformed or cross-scope inputs. With `--driver`, they also open a fresh quick observer run and verify its outcome totals.

The M10 checks exercise both scanner traces, extension by one input bit, separate predictions and outcomes, timeout counting and invalid reports. Add `--proof-run ../runs/m10-dev` to check a local run against the Python report or `--frontend --proof-preview` to regenerate the scanner preview.

The witness tests load the five controls and reject changed states, reversed bits, incorrect periods, altered sweeps and mismatched sources. Use `--frontend --witness-preview` to refresh [the static cycle report](witness-preview.png). If all 82 retained records have been exported to one directory as `15043.json` and so on, add `--witnesses DIR` to verify every import and all 174 trace views.

The optional front-end pass renders the initial explorer, offline viewers and, with `--driver`, the analysis and comparison reports. Add `--preview` to write the explorer and comparison images, `--export-preview` for the saved pair image, `--history-preview` for the history image or `--observer-preview` for the blind scatter and playback panel. The tests do not drive live clicks or system dialogs. On a configured WolframScript installation, `wolframscript -file test.wls` also runs the kernel checks.
