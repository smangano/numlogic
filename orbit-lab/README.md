# Orbit Lab

**Which small edits to an arithmetic rule change the behavior of its orbits as we allow longer inputs?**

Orbit Lab traces a rule on exact nonnegative integers. Give it a JSON expression and a seed. You can request a fixed number of steps or ask whether the orbit falls below its seed by a deadline. Later milestones will compare neighboring rules and search for the first input where a guarantee changes.

[Roadmap and progress](ROADMAP.md) · [Trace](milestones/M01-trace.md) · [Analysis](milestones/M02-outcomes.md) · [Reference cases](CONTROLS.md) · [Research background](../notes/orbit-feedback-design.md)

## Start in Wolfram

Open [OrbitLab.nb](wolfram/OrbitLab.nb) in Wolfram Desktop or Mathematica and choose **Evaluation → Evaluate Notebook**. Under **Run a Python rule**, select **3729 A**, leave the seed at 504 and click **Run Python**. Move the tick slider to inspect the bit-length chart and binary states. Select **3729 B** and rerun to see what the edit changes.

Under **Analyze a run**, click **Analyze** with the defaults. Use **Deadline 64** and **Descent 86** to compare two points on the same orbit. Rule 5638 first falls below 1,008 at tick 86, so the answer for tick 64 stays **No**.

The [notebook guide](wolfram/README.md) covers custom files, `RunOrbitTrace` and `RunOrbitAnalysis`. The Python panels default to limits of 4,096 steps and 8,192 bits per state. The local Wolfram examples and saved trace remain usable without Python.

## Start at the command line

Use Python 3.9 or newer. No installation or third-party package is needed. From the repository root, enter `orbit-lab/` and run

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

## The first demonstration

Take two expressions that differ by just one operator. Here `^` means bitwise XOR.

~~~text
A(x) = ((x+x) ^ (x^x)) & ((x<<6) ^ (x+7))
B(x) = ((x+x) ^ (x+x)) & ((x<<6) ^ (x+7))
~~~

From 504, A produces 1,008, 2,016, 4,032 and so on. B returns zero immediately. Both pass a 32-step descent check on every start from 2 through 255. The first failing start for A is 504. The [six consecutive ones in its binary representation](../notes/orbit-feedback-design.md#why-504-doubles-forever) explain the doubling.

M01 replays the witness. Finding the minimum failing seed automatically belongs to M03.

## Working one milestone at a time

The [roadmap](ROADMAP.md) is the status record. Each linked brief gives one assignment, its dependencies, exclusions and acceptance checks. Start a new branch from current `main` for each milestone (`M2` for M02, `M3` for M03 and so on). Open a pull request against `main` and keep review fixes on that branch. To start an AI session, use a request like this.

> Implement Orbit Lab M03 only. Read the repository AGENTS.md, orbit-lab/README.md, the roadmap and the M03 brief. Run its acceptance checks. Update the milestone row and record the commands, results and remaining risks. Stop at the milestone boundary.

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
