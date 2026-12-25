# Orbit Lab

**Which small edits to an arithmetic rule change the behavior of its orbits as we allow longer inputs?**

Orbit Lab traces a rule on exact nonnegative integers. Give it a JSON expression and a seed, or compare two neighboring rules on every seed in a range. You can ask whether each orbit falls below its starting value by a deadline and find the first start that breaks the guarantee.

[Roadmap and progress](ROADMAP.md) · [Trace](milestones/M01-trace.md) · [Analysis](milestones/M02-outcomes.md) · [Pairs](milestones/M03-pairs.md) · [Save and replay](RUNS.md) · [Historical experiment](HISTORICAL.md) · [Observers](OBSERVERS.md) · [Witnesses](WITNESSES.md) · [Reference cases](CONTROLS.md) · [Research background](../notes/orbit-feedback-design.md)

**[M10 · Choose a proof search](PROOF-SELECTION.md).** The new local driver learns from how circuits grow (G), a fixed Boolean circuit (B), short integer orbits (O) and their combinations. Run both proof methods, replay successes in Lean and refit on saved evidence without calling any AI service. The notebook includes a development run.

**[Comparing machines before cycle entry](MACHINE-COMPARISONS.md)** uses 1,024-tick windows on 16 machines, including shortcut Collatz, solved controls and all seven open scanner representatives. [Results, plot and replay](../results/transients/README.md) show how the measurement scale affects 1494 versus Collatz and why growing or flat widths can be misleading. Open [TransientComparison.nb](../notebooks/TransientComparison.nb) locally to view or refresh the chart in Mathematica.

## Start in Wolfram

For M10, open [OrbitLab.nb](wolfram/OrbitLab.nb) and go to **[Choose a proof search](wolfram/README.md#choose-a-proof-search)**. Try scanners 315 and 321 on seed 21. Click **Open M10 example**, inspect a prediction, then **Reveal outcomes**. The [saved results](wolfram/proofs/) work offline.

Open [OrbitLab.nb](wolfram/OrbitLab.nb) in Wolfram Desktop or Mathematica and choose **Evaluation → Evaluate Notebook**. Under **[Inspect a witness](wolfram/README.md#inspect-a-witness)** click **Open witness**. Pair 15043 returns to 1,466 in eight steps. Compare the [closing transition](wolfram/witness-preview.png) with the neighboring rule, which falls below the same seed in two steps. Five [reference cases](WITNESSES.md) work offline.

Under **[Explore observer measurements](wolfram/README.md#explore-observer-measurements)** choose **Small orbits**. Click a point to inspect its trace. The highlighted example starts at 220, reaches 155 bits at tick 23 and falls to zero at tick 24. After exploring the numerical evidence, use **Show outcomes** in the separate panel to see the actual labels and ranks. The [gallery](wolfram/observers/) works offline.

Under **[Browse the historical replay](wolfram/README.md#browse-the-historical-replay)** click **Open history**, choose **Follow-up** and select **3729**. The two machines start at 504. At tick 1 the parent reaches zero and the child reaches 1,008. The [82 saved comparisons](wolfram/historical.json) work offline.

In **[Open a saved pair](wolfram/README.md#open-a-saved-pair)** click **Open example**. Move between **Start**, **Descent 1**, **Deadline 32** and **Horizon 96**. You can inspect the [saved comparison](wolfram/3729.export.json) offline without Python or the original database.

Under **Compare neighboring rules**, click **Compare**. The default pair differs by one operator. Both rules pass at **8 bits**. At **9 bits**, Orbit Lab finds the first miss at 504. Move the shared slider past tick 1. The right side says **no state** because its run already stopped at zero.

Under **Run a Python rule**, select **3729 A**, leave the seed at 504 and click **Run Python**. Move the tick slider to inspect the bit-length chart and binary states. Select **3729 B** and rerun to see what the edit changes.

Under **Analyze a run**, click **Analyze** with the defaults. Use **Deadline 64** and **Descent 86** to compare two points on the same orbit. Rule 5638 first falls below 1,008 at tick 86, so the answer for tick 64 stays **No**.

The [notebook guide](wolfram/README.md) covers custom files, `RunOrbitTrace`, `RunOrbitAnalysis` and `RunOrbitComparison`. The Python panels default to limits of 4,096 steps and 8,192 bits per state. The comparison panel defaults to a maximum exclusive cutoff of 4,096. The local Wolfram examples and saved trace remain usable without Python.

## Start at the command line

Use Python 3.9 or newer. The trace commands need no third-party packages. [M10 proof collection](PROOF-SELECTION.md) additionally uses Lean, with optional scikit-learn for ensembles. From the repository root, enter `orbit-lab/` and run

~~~sh
cd orbit-lab
python3 -B -m orbitlab trace examples/3729-a.json --seed 504 --steps 3
python3 -B -m orbitlab trace examples/3729-b.json --seed 504 --steps 3
~~~

Each call writes one [trace](wolfram/README.md#trace-format) to standard output. The seed is tick zero. Every requested update is included, even after a repeat or a zero.

~~~json
{"format": "orbit-lab.trace.v1", "rule": "Pair 3729 A", "states": ["504", "1008", "2016", "4032"]}
~~~

~~~json
{"format": "orbit-lab.trace.v1", "rule": "Pair 3729 B", "states": ["504", "0", "0", "0"]}
~~~

To reopen a result later, redirect standard output to a JSON file. Diagnostics go to standard error and failed calls exit with a nonzero status. Run the Python tests from the same directory.

~~~sh
python3 -B -m orbitlab trace examples/shortcut.json --seed 27 --steps 96 > /tmp/shortcut.trace.json
python3 -B -m unittest discover -s tests
~~~

### Limit a growing trace

Use `--max-bits` to require every state, including the seed, to fit in a positive number of bits. For example, 4,032 needs 12 bits. The first command succeeds and the second exits with status 2 at tick 3, leaving standard output empty.

~~~sh
python3 -B -m orbitlab trace examples/3729-a.json --seed 504 --steps 3 --max-bits 12
python3 -B -m orbitlab trace examples/3729-a.json --seed 504 --steps 3 --max-bits 11
~~~

The width limit applies to completed states. Intermediate calculations stay exact and can be wider. With `--max-bits` the CLI checks widths first, then replays the rule to stream the JSON. Without that option it streams in one pass. Neither mode stores the full list. A reader that closes the pipe early ends the run quietly with status 1. Use the output only after a successful exit.

## Analyze one orbit

The **deadline** is the last tick that counts toward a yes. The **horizon** is the last tick to inspect. It defaults to the deadline and can be later. Both start counting from the seed at tick zero. A descent must be strictly below the original seed. Falling from 8 to 4 on the orbit from 3 does not qualify.

~~~sh
python3 -B -m orbitlab analyze examples/5638.json --seed 1008 --deadline 64 --horizon 96
~~~

~~~json
{
  "format": "orbit-lab.analysis.v1",
  "rule": "Pair 5638 A",
  "seed": "1008",
  "deadline": 64,
  "horizon": 96,
  "max_bits": 8192,
  "answer": "no",
  "witness": {"kind": "descent", "tick": 86, "value": "0"},
  "stop_reason": "descent",
  "ticks": 86,
  "last_state": "0"
}
~~~

The report separates the original answer from the event that stopped the run.

| First stop | Answer | Evidence |
|---|---|---|
| `descent` | `yes` through the deadline, `no` afterward | First tick and value below the seed |
| `repetition` | `no`, even before the deadline | First repeated value, its earlier `entry_tick` and the cycle's `period`. A deterministic rule will replay that cycle. |
| `horizon` | `no` | The run reached the horizon without either event. |
| `bit_limit` | `unknown` before the deadline, `no` at or after it | The first state wider than `--max-bits` was computed exactly. No further step was taken. |

The width limit defaults to 8,192 bits and includes the seed. For example, from 504, rule 3729 A reaches 1,008 and then 2,016. A 10-bit limit stops at tick 2. That establishes a miss through tick 2 and leaves tick 3 undecided. A cutoff gives no evidence of unbounded growth.

~~~sh
python3 -B -m orbitlab analyze examples/3729-a.json --seed 504 --deadline 3 --max-bits 10 --include-trace
python3 -B -m orbitlab analyze examples/15043.json --seed 1466 --deadline 64
~~~

`ticks` counts actual updates. `last_state` records the value at that tick. The witness is `null` for a horizon or width stop. Add `--include-trace` to embed the entire observed prefix as an M01 [trace](wolfram/README.md#trace-format). All three answers are successful reports. Invalid requests exit with status 2.

The CLI writes states and seeds as unsigned decimal strings. Its counters are limited to $2^{53}-1$ so those JSON numbers stay exact in readers using double precision.

**Long runs.** Exact repeat detection keeps the observed states and their first ticks in memory. The `analyze` CLI defaults to at most 65,536 actual updates. A large deadline can still succeed if the run stops early. If another step is needed, the command exits with status 2 and no report. It never silently shortens the horizon. Raise `--max-steps` explicitly for longer runs after considering memory use. This guard is separate from `--max-bits`, which produces a report with the exact cutoff state.

### Analyze a Python function

Pass a deterministic step function on nonnegative integers. For a JSON rule, pass its `step` method. The [bit-5 control](CONTROLS.md#small-regression-cases) uses an ordinary Python function.

~~~python
from orbitlab import Descent, analyze

def bit_five(x):
    return 1 if x & 32 else x + 1

run = analyze(bit_five, 64, deadline=32, horizon=40)
assert run.answer == "no"
assert run.states[32] == 96
assert run.witness == Descent(tick=33, value=1)
~~~

The [Python function](orbitlab/analysis.py) accepts an optional `max_steps` guard and raises `ValueError` before an extra update. Its default is `None` for callers managing their own budgets. The bit limit checks completed states and does not bound intermediate calculations or total memory.

## Rule format

A rule is a UTF-8 JSON object with exactly three fields. The version is `orbit-lab.rule.v1`, the name is a nonblank label, and the expression is a tree. Here is [shortcut Collatz](examples/shortcut.json).

~~~json
{
  "format": "orbit-lab.rule.v1",
  "name": "Shortcut Collatz",
  "expr": ["parity",
    ["shr", ["add", ["add", ["add", "x", "x"], "x"], 1], 1],
    ["shr", "x", 1]
  ]
}
~~~

| Expression | Result during one tick |
|---|---|
| `"x"` | Current state, the same throughout this tree |
| An unsigned JSON integer | Literal value. Signs (including `-0`), booleans, floats and quoted numbers are invalid. |
| `["add", a, b]` | Sum of the two expressions |
| `["and", a, b]`, `["or", a, b]`, `["xor", a, b]` | Bitwise AND, OR or exclusive OR |
| `["shl", a, k]`, `["shr", a, k]` | Shift the value of `a` left or right by `k` bits. The count must be an integer literal from 0 through 65,536. |
| `["parity", odd, even]` | Evaluate the first branch when the current state is odd and the second when it is even. |

Each path from the root to a leaf can contain at most 128 operations. A leaf alone has depth zero. The interpreter validates both branches and both shift directions before the first tick, even for zero steps. No code is evaluated from the rule file. These limits guard against accidental deep nesting and oversized shifts. They do not bound total work or memory.

The [Python API](orbitlab/rules.py) keeps the original tree for round trips. Its states are integers. The trace JSON uses decimal strings so other tools can read them without rounding.

~~~python
from pathlib import Path
from orbitlab import Rule

rule = Rule.from_json(Path("examples/shortcut.json").read_text(encoding="utf-8"))
assert rule.step(3) == 5
assert rule.trace(3, 4) == [3, 5, 8, 4, 2]
assert rule.to_dict()["expr"][0] == "parity"
~~~

`Rule.trace` returns a list. Use `Rule.iter_trace` to consume one state at a time. Both accept the optional keyword `max_bits` and raise `ValueError` at the first state that exceeds it. The iterator checks each state before yielding it.

## Compare neighboring rules

### The first demonstration

Take two expressions that differ by just one operator. Here `^` means bitwise XOR.

~~~text
A(x) = ((x+x) ^ (x^x)) & ((x<<6) ^ (x+7))
B(x) = ((x+x) ^ (x+x)) & ((x<<6) ^ (x+7))
~~~

From 504, A produces 1,008, 2,016, 4,032 and so on. B returns zero immediately. Both pass a 32-step descent check on every start from 2 through 255. The first failing start for A is 504. The [six consecutive ones in its binary representation](../notes/orbit-feedback-design.md#why-504-doubles-forever) explain the doubling.

From `orbit-lab/`, test all 510 starts from 2 through 511, including the smaller range through 255.

~~~sh
python3 -B -m orbitlab compare examples/3729-a.json examples/3729-b.json \
  --small-cutoff 256 --cutoff 512 --deadline 32
~~~

The `orbit-lab.comparison.v1` report gives `baseline.outcome = both_pass`, `outcome = one_pass` and `hit = true`. A passes 509 starts, B passes all 510. A's `minimum_failure` is `"504"` and `minimum_width` is 9. The finite test alone establishes a miss through tick 32.

| Report field | How to read it |
|---|---|
| `parent`, `child` | The first and second supplied files, respectively. The labels A and B describe [historical outcomes](CONTROLS.md#original-paired-rules). The original edit for 3729 ran from B to A. |
| `status` on each side | One miss proves `fail`. Every seed must descend in time for `pass`. Otherwise the answer is `unknown`. |
| `first_failure`, `minimum_failure` | The first observed miss and the verified minimum. The minimum and its width stay null if an earlier start remains unresolved. |
| `same_values_below`, `first_different_input` | The exclusive bound of one-step agreement starting at zero, and the first differing input as a decimal string if seen. For 3729 these are `3` and `"3"`. Both rules still descend from 3. |
| `miss_count`, `unknown_count` | Totals for the entire range on each side. Together with `passed` they sum to `tested`. |
| `misses`, `unknowns` | Every non-passing [analysis](#analyze-one-orbit), in seed order, with the exact last state, stop reason and any witness. |
| `outcome` | `both_pass`, `one_pass`, `both_fail` or `inconclusive` if either rule remains unknown. |
| `baseline`, `hit` | With a smaller cutoff, a hit requires two small passes and exactly one larger pass at the same deadline. A definite disqualification gives false. Missing or unresolved eligibility gives null unless a hit is already ruled out. |
| `focus` | Both observed traces from the first known miss on either side, otherwise the first unknown, otherwise 2. Set `--focus-seed` to inspect another tested start without changing the sweep. |

The CLI defaults to 65,536 starts per rule (`--max-seeds`) and a maximum comparison horizon of 65,536 (`--max-steps`). Both guards run before the first rule evaluation. The horizon defaults to the deadline. Even if every orbit could stop early, a comparison must budget for the full horizon. Single-orbit `analyze` still charges actual steps. The [bit limit](#analyze-one-orbit) applies independently to each start.

### One-step agreement

The [historical check](https://github.com/smangano/numlogic/blob/839ca97/claude/review/checks/feedback_target_baselines.py#L144-L147) includes inputs 0 and 1. The descent test still begins at 2. With a positive horizon the driver compares the two rules on 0 and 1 as needed and reuses tick 1 from the remaining starts. A zero horizon checks nothing. An input wider than the bit limit ends the check. When `first_different_input` is null, use `same_values_below >= b` to confirm agreement on every input below `b`.

An orbit can leave that range. Consider two rules that send odd inputs to 4. On even inputs one shifts right by 2 bits and the other by 3. Their outputs on 0 through 3 agree, yet from 3 the histories are `3 → 4 → 1` and `3 → 4 → 0`. Both pass the two-tick descent test. Keep the agreement fields for analysis after scoring, since computing them can use inputs outside a future observer's allowance.

### Limit the evidence in a report

By default the driver and notebook keep every miss and unknown. For a smaller report, supply `--evidence-limit N` or pass `evidence_limit=N` to Python's `compare`. Use a positive integer. This selects the separate `orbit-lab.comparison-summary.v1` format so readers can distinguish a sample of the evidence from a full record.

~~~sh
python3 -B -m orbitlab compare examples/16813.json examples/16813-b.json \
  --small-cutoff 256 --cutoff 4096 --deadline 64 --horizon 96 --focus-seed 4015 --evidence-limit 1
~~~

The summary keeps the first `N` misses and the first `N` unknowns per side in seed order. Here A has four misses. Its list keeps the minimum at 4,009 and the two focus traces still show 4,015. The limit affects neither coverage nor decisions. It bounds the number of stored records. Wide states and long focus traces can still be large.

### Generate and replay an edit

~~~sh
python3 -B -m orbitlab compare --generate configs/demo.json --index 0 --cutoff 16 --deadline 32
~~~

The [generator guide](configs/README.md) explains how to change the grammar and reproduce a draw. The report records the configuration and index. You can also replay a pair directly from its unsimplified parent and edit.

~~~python
from pathlib import Path
from orbitlab import GeneratorConfig, compare, generate_pair, replay_edit

config = GeneratorConfig.from_json(Path("configs/demo.json").read_text(encoding="utf-8"))
parent, child = generate_pair(config, index=0)
pair = compare(parent, child, cutoff=16, deadline=32)["pair"]
assert replay_edit(parent, pair["edit"], pair["child"]["name"]) == child
~~~

In `orbit-lab.pair.v1`, the path indexes the original JSON expression from zero. For 3729 A → B, `[1,2,0]` selects the operator in `["xor","x","x"]`. The record keeps both subtrees. An edit may replace a binary operator, flip a shift direction or change a literal or shift count by one. Costs count all operations and literal occurrences, including shift counts and repeated subtrees. Literal bits count zero as one bit.

`pair_id` identifies the two ordered expression trees in either pairing direction. `family_id` groups edits of the same kind at the same site with the rest of the tree fixed. Neither uses names or outcomes. A family identifies a shared expression context and says nothing about historical ancestry. When reading supplied expressions with large literals, use a JSON reader that preserves arbitrary-size integers.

## Save and replay a run

From `orbit-lab/`, verify the bundled example or save a new experiment using the [run guide](RUNS.md). It covers batch checkpoints, recovery, compatibility checks and exports.

~~~sh
python3 -B -m orbitlab replay wolfram/3729.export.json
~~~

The command checks the file and repeats the comparison with the recorded settings. It returns `verified: true` only if the records agree, including both traces and every retained miss and unknown. The [Wolfram viewer](wolfram/README.md#open-a-saved-pair) displays the saved evidence without rerunning the experiment.

For larger runs, [skip the larger test after a definite small-range failure](RUNS.md#skip-ineligible-pairs-and-limit-stored-evidence) with `--stop-on-reject` and bound the stored lists with `--evidence-limit N`. Both settings also work with `compare`. The default still checks every seed and saves all evidence. See the [runtime change guide](RUNS.md#resume-after-a-python-or-driver-update) before resuming a run after an upgrade.

## Reproduce the historical experiment

From `orbit-lab/`, run `python3 -B -m orbitlab historical --quick`. The first 781 proposals yielded 128 eligible pairs and one hit. **The replay passes and the feasibility screen fails.** The original minimum was eight hits. Training remains on hold.

The [full replay](HISTORICAL.md) checks all 20,000 pairs against the pinned scripts using a specialized screen. It runs the general comparison engine on the 82 saved pairs. Use `python3 -B -m orbitlab historical --full --check-all` to [verify the general engine on all 20,000](HISTORICAL.md#verify-the-general-evaluator), or `python3 -B -m orbitlab historical --pair 3729` to check a single pair. These commands need the original scripts in the repository. The notebook can read the saved summary on its own.

## Measure an observer

From `orbit-lab/`, create a fresh output directory with a quick run.

~~~sh
mkdir -p runs
python3 -B -m orbitlab observe --quick --output runs/quick
~~~

Use `--full` for all 20,000 pairs or `--records runs/eligible.jsonl` to reuse [verified historical records](HISTORICAL.md). The [observer guide](OBSERVERS.md) explains the scores, costs, tie handling and results by family. The 24 larger probes flagged 59 of 80 hits and two non-hits. Adding the small-orbit top 100 brought the total to 69 hits and 85 non-hits. These figures describe development cases that informed the scoring design.

## Explain a historical witness

From `orbit-lab/`, choose a pair from the [82 retained comparisons](wolfram/historical.json).

~~~sh
mkdir -p runs
python3 -B -m orbitlab explain --pair 16813 --output runs/16813
python3 -B -m orbitlab explain --check runs/16813/witness.json
python3 -B -m orbitlab explain --verify runs/16813/witness.json
~~~

Read `runs/16813/report.md` or open `witness.json` in the notebook. Seed 561 descends one tick late. Seed 4,009 explains why extending the deadline to 64 still leaves a miss. Use `--check` to test the claims directly from the rules and `--verify` to reproduce the historical record exactly. Each export includes a [standalone Python checker](WITNESSES.md#two-ways-to-check-a-record) for readers without the repository.

## M08 decision

[The review](SCREENING.md#what-changed-after-review) found that ranking by the slower rule's maximum descent time recovered more historical hits on average than ranking by the gap between the two maxima. [Reproduce the comparison](SCREENING.md#reproduce-the-historical-counts) or [inspect a witness](WITNESSES.md). M08 ended with a documented stop before fresh sampling or training.

The [M09 redesign](DISCOVERY.md) explored how to evaluate evolving machines and fitness functions. [Review of six examples](DISCOVERY.md#review-of-the-six-examples) led us to retire the cycle/growth catalogue before running an evolutionary comparison.

The [three-state proof audit](PROOF-BOUNDARY.md) uses the existing machine census to ask how often a single edit changes which proof works, even when every input eventually cycles under both rules. It includes two worked examples and a reproducible comparison with a direct width check.

## Working one milestone at a time

The [roadmap](ROADMAP.md) is the status record. Each linked brief gives one assignment, its dependencies, exclusions and acceptance checks. Start a new branch from current `main` for each approved milestone (`M2` for M02, `M3` for M03 and so on). Open a pull request against `main` and keep review fixes on that branch. [M09](milestones/M09-learning.md) requires an explicit go decision.

A milestone is complete when a fresh checkout can reproduce its acceptance evidence. If a check fails, record the failing input and leave the milestone open. Keep each change reviewable on its own. A research result may be negative and still satisfy every software check.

### Handoff to the next session

When finishing a milestone, append a dated entry to its brief and link it from the roadmap. Include the following information.

- What changed and which files or interfaces the next session should read.
- Exact commands, working directory, versions, configuration and observed results.
- Any skipped checks, decisions that changed the plan, and the smallest remaining failure.
- The next eligible milestone or the reason work should pause.

## Project boundaries

The Python package, command line, tests, examples and configuration live under this directory. Generated databases, caches and large reports stay local. Existing [experiment scripts](../experiments/README.md) stay in place as reference implementations. The commands in the briefs are **proposed acceptance examples** until their milestone is complete.

The [repository research rules](../AGENTS.md) apply throughout. Reproducing existing controls is ordinary engineering. New research and potentially novel findings require source checks, independent criticism from Claude and a recorded decision. The original [learning trial](../notes/orbit-feedback-design.md#what-survived-the-checks) stopped before training. Building this driver does not reopen it.
