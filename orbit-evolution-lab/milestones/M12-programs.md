# M12 · Let programs invent measurements

[Roadmap](../ROADMAP.md) · Requires [M11](M11-referee.md) · Branch `M12`

**Demonstration.** Inspect an anonymous program on a binary word, trace its intermediate values, modify a subexpression and submit the resulting claim to the independent referee.

## Deliverables

- A typed program tree for bits, exact integers, words, tuples and predicates. Include literal costs, arithmetic, comparisons, Boolean operations, word cuts, concatenation, conditionals, parameters and calls to previously defined functions. Include a pass over a finite word carrying a tuple of values. Multiple values let a program track both a current quantity and the best so far.
- Generic constructors for statements about ticks, representations, comparisons and sets. Keep the language of programs separate from the supported proof rules. Preserve a precise unverified proposal when its proof form is unsupported.
- A deterministic interpreter with budgets on operations, allocation, call depth and output size. Interpreted data have no access to the filesystem, network, system clock, evaluator or other runs. Record limits as outcomes. Never evaluate arbitrary submitted source.
- Reproducible generation, typed mutation and subtree exchange. Keep random draws and directed combinations runnable without selection. A fragment can survive even when its parent is refuted. Save parents, dependency versions, original and normalized forms, length cost and distinguishing tests.

## Acceptance

- [ ] The private referee can encode each reference measurement and claim in this language and pass it to M11. No built-in operation names the required statistic, terminal set, price vector, machine or seed.
- [ ] Derive the required reference building blocks using the same production rules as the sampler. Show the configured size and literal limits admit the references. Round-trip trees and replay a fixed mutation history. Reject ill-typed or recursive calls in this version.
- [ ] Hold the task data fixed and perturb hidden metadata and reference files. Generated proposals are unchanged. Reject any known solution introduced via imports. Keep valid distinct expressions that merely coincide on samples.
- [ ] **Wolfram.** Display the tree, types, cost, per-bit accumulator and before/after edit. Replay a small example without the driver and compare every value with a saved interpreter trace.

**Handoff to [M13](M13-rediscovery.md).** Freeze the initial language, documented mutation distribution and test-only oracle. A proof being expressible is a prerequisite for interpreting a miss. Finding it by chance during development is calibration data.
