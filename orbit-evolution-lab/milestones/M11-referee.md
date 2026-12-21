# M11 · Can the referee recognize a valid discovery?

[Roadmap](../ROADMAP.md) · [Reference cases](../REDISCOVERY.md#reference-cases-for-the-referee) · First implementation branch `M11`

**Demonstration.** Submit a valid argument, change one premise and see exactly why the second submission fails. Start with 321 and 25902 side by side. Finish with the delayed comparison for 17169 and the exceptional set for 17262.

## Build in this order

1. Create the local driver, test directory and data-only case format under `orbit-evolution-lab/`. Reuse the [scanner](../../orbit-lab/orbitlab/scan.py) via a read-only adapter. Compare decoded rows and ticks on 0 through 255 with an independent implementation. Include a wide input, states renamed consistently and a rejected nonsilent tail.
2. Define generic evidence for eventual repetition. Permit descent to a set whose later trajectory is controlled, a bound on width from delayed nonincrease, and a reduction to a checked target through a finite-to-one map. Give each premise a typed statement and an independent verdict. Check the domains, the exceptional cases and why the pieces imply the requested conclusion.
3. Keep a private reference suite. Build each reference as a submission using the same data format, resource limits and check path available to search. Compare with the existing Lean result. A machine-specific script or a trusted step accepting the desired conclusion by name is insufficient. If a general rule is missing, record the gap and implement or review that rule before scoring the family.
4. The checker controls imports, constructs the proposition and validates the evidence. Audit all theorem dependencies. For Lean run the pinned toolchain, check allowed axioms and replay the kernel as in the [existing driver](../../orbit-lab/orbitlab/proof_search.py). Reject placeholders and answer-key dependencies. Keep any independently justified finite automaton check explicitly distinguished from kernel replay. Record costs including failed checks.

## Acceptance

- [ ] Each of the four intact arguments passes. Each named alteration fails for the stated reason. Verify zero and the terminal-set step separately.
- [ ] Reject wrong-machine, missing-premise, cyclic, vacuous and unsupported proof substitutions. Distinguish a counterexample to the claim from a rejected derivation. No escaping control receives a repetition certificate.
- [ ] The 13173 submission remains conditional before its partner arrives, then closes with both dependencies recorded.
- [ ] **Wolfram.** Load a saved check, inspect its premises, step to the exact counterexample and compare with the accepted version offline. A corrupt record gives a visible error.
- [ ] Publish a replay command, costs, assumptions, accepted forms and explicit gaps. A second process reproduces each verdict.

**Handoff to [M12](M12-programs.md).** Freeze version 1 of the evidence interface. Stop the comparison on a failed control. Do not run population search here.
