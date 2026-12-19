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

- [ ] The two commands return the state sequences 504, 1008, 2016, 4032 and 504, 0, 0, 0. Zero steps return just the start.
- [ ] Shortcut Collatz takes 3 to 5 and 8 to 4. A shift of $2^{100}$ left by one returns $2^{101}$ exactly.
- [ ] Malformed operations, bad arity, negative shifts, negative input and negative tick counts produce a useful error and nonzero exit. Input cannot execute Python source.
- [ ] Round-trip both original expression trees without simplifying away the edit. Tests pass in a fresh checkout. Add the actual commands and expected output to the project guide.
- [ ] Add a Wolfram wrapper for the CLI using an argument list and explicit working directory. Check exit status before decoding. From the notebook, request the 96-step 504 trace, compare all states with the [example](../wolfram/3729-a.trace.json), and show failed calls as errors. The example must still work with no CLI installed.

**Stop here.** No cycle detection, mutation, statistics or proof inference. Hand off the rule and trace schemas to [M02](M02-outcomes.md).
