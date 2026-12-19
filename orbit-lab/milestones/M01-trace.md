# M01 · Trace one exact integer rule

[Roadmap](../ROADMAP.md) · No prerequisites · [Controls](../CONTROLS.md#small-regression-cases)

**User story.** Give me a rule, a starting integer and a tick count. Show me every state so I can check the calculation by hand.

## Scope for the first session

Work under `orbit-lab/`. Create the Python package `orbitlab/`, a module entry point, `examples/` and `tests/`. Use standard-library Python with no database or external services. Keep rule evaluation independent of argument parsing and printing.

1. Write tests for the two [504 rules](../README.md#the-first-demonstration) and shortcut Collatz. Use examples named `3729-a.json`, `3729-b.json` and `shortcut.json`.
2. Define a versioned JSON tree for `x`, nonnegative literal values, addition, bitwise AND, OR and XOR, shifts by nonnegative literals, and a branch selected by the low bit of the current state. Specify operand order, including odd and even branches. Validate the whole tree before execution. Interpret only the allowed operations.
3. Evaluate a single step on nonnegative Python integers. Return exactly the requested number of updates, including after zero or a repeated state. Emit one [version 1 JSON trace](../wolfram/README.md#trace-format) to standard output. Keep diagnostics on standard error.
4. Verify the CLI from inside `orbit-lab/` and record the supported Python version.

~~~sh
python3 -B -m unittest discover -s tests
python3 -B -m orbitlab trace examples/3729-a.json --seed 504 --steps 3
python3 -B -m orbitlab trace examples/3729-b.json --seed 504 --steps 3
~~~

## Acceptance

- [x] The two commands return the state sequences 504, 1008, 2016, 4032 and 504, 0, 0, 0. Zero steps return just the start.
- [x] Shortcut Collatz takes 3 to 5 and 8 to 4. A shift of $2^{100}$ left by one returns $2^{101}$ exactly.
- [x] Malformed operations, bad arity, negative shifts, negative input and negative tick counts produce a useful error and nonzero exit. Input cannot execute Python source.
- [x] Round-trip both original expression trees without simplifying away the edit. Tests pass in a fresh checkout. Add the actual commands and expected output to the project guide.
- [x] Add a Wolfram wrapper for the CLI using an argument list and explicit working directory. Check exit status before decoding. From the notebook, request the 96-step 504 trace, compare all states with the [example](../wolfram/3729-a.trace.json), and show failed calls as errors. The example must still work with no CLI installed.

**Stop here.** No cycle detection, mutation, statistics or proof inference. Hand off the rule and trace schemas to [M02](M02-outcomes.md).

## Handoff 2026-12-19

**Complete.** Verified [implementation 729faaa](https://github.com/smangano/numlogic/commit/729faaa) in a fresh local checkout of `orbit-lab/` in a path with spaces. The [interpreter](../orbitlab/rules.py) validates both branches before execution and preserves the [rule tree](../README.md#rule-format). The [CLI](../orbitlab/__main__.py) emits the [exact trace format](../wolfram/README.md#trace-format). Use [RunOrbitTrace or OrbitRunner](../wolfram/README.md#run-a-python-rule) to call it from Wolfram.

From `orbit-lab/` on macOS ARM64, run the three commands above, then

~~~sh
/usr/bin/python3 -B -m unittest discover -s tests
kernel=/Applications/Wolfram.app/Contents/MacOS/WolframKernel
"$kernel" -noinit -noprompt -script wolfram/build.wls
"$kernel" -noinit -noprompt -script wolfram/test.wls --driver --frontend
git diff --exit-code --stat
~~~

- Python 3.15.2 and 3.9.6 each passed 13 tests. The two CLI results match the [published examples](../README.md#start-at-the-command-line). A 5,001-digit seed also round-tripped through the CLI.
- Wolfram 15.0.1 passed 25 checks. Both the generated comparison cell and the saved Run Python button action reproduced all 97 states. The error checks cover a missing file, an unavailable interpreter and invalid arguments. Rebuilding produced no tracked changes.
- Copied only `wolfram/` to a separate directory and ran `"$kernel" -noinit -noprompt -script test.wls` there. All 17 standalone checks passed without the Python package.

**Limits.** Tests evaluated the notebook cells and button action programmatically and rendered the initial explorer. Live mouse clicks and file chooser dialogs were not automated. M01 holds the full trace in memory. [M02](M02-outcomes.md) should use `Rule.step` to implement bounded analysis separately, preserving tick zero and the behavior of `trace`.

## Review follow-up 2026-12-19

[PR #4](https://github.com/smangano/numlogic/pull/4) adds [rule and trace limits](../README.md#limit-a-growing-trace), streaming CLI output, the three missing [original trees](../CONTROLS.md#rules-for-the-small-tests), and a regression for displaying zero. The CLI now streams in one pass or checks widths and replays in two. The Python list API and the notebook still retain all states. The notebook runner defaults to 4,096 steps and 8,192 bits per state. These are configurable input and state limits, with no elapsed-time guarantee.

Repeated the acceptance commands above in a fresh checkout of [11f6954](https://github.com/smangano/numlogic/commit/11f6954) on the same machine. Python 3.9.6 and 3.15.2 each passed 24 tests. Wolfram 15.0.1 passed 36 checks with `--driver --frontend`, including 97 matching states for each of six rules. The standalone copy passed 20 checks. The rebuild left the checkout clean. Live mouse and file chooser interactions remain untested.

The [M02 brief](M02-outcomes.md) now calls for a step function so the analyzer can also test the bit-5 control. The JSON interpreter retains its existing operations.
