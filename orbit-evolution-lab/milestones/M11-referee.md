# M11 · Generate evidence and check it independently

[Roadmap](../ROADMAP.md) · [Reference cases](../REDISCOVERY.md#reference-cases-for-the-referee) · [Review and response](https://github.com/smangano/numlogic/blob/ddd962c/MESSAGE_BOARD.md#L11356-L11416) · First implementation branch `M11`

**First test.** Give the driver a scanner, a proposed measurement and its parameters. Withhold the proof. Can the driver generate one certificate covering all inputs, replay it independently and explain why a changed premise fails? Use the same code on a second scanner before adding another proof method.

## Who supplies what?

1. **The proposer** supplies data describing a total measurement program and a claim. M11 uses private reference candidates. M12 will supply programs through the same interface. The reference proofs, machine names and archived answers stay outside both the producer and the referee.
2. **The producer** constructs evidence from the transition table and candidate. Select the procedure by the form of the claim. Save its assumptions, intermediate obligations, evidence and cost, including failed attempts.
3. **The referee** rebuilds the proposition from the submitted data in a clean process. Check every premise, including the connection between the program and the measurement in the proof. For Lean, control imports, audit dependencies and allowed axioms, and replay the pinned kernel. Label an independently checked automaton certificate separately. Charge production and checking to the same slot.

## Two ways to prove eventual repetition

**Descent.** For a total natural-number score $R$, a delay $k\ge0$ and a period $p>0$, check for every $x\ge0$ that

$$F^{k+p}(x)=F^k(x)\quad\text{or}\quad R(F(x))<R(x).$$

An orbit without a repeated state would force an infinite strict descent. Both the binary rank and counter methods below use this rule.

**Bounded width.** A score that bounds the bit length can stay constant. Prove that after a delay it never increases over a fixed positive gap, allowing a finite set of exceptions whose images across the gap have bounded cost. Bound each time class modulo the gap from its initial value and those exceptional costs. Only finitely many words remain possible on each orbit.

## Three evidence producers, in build order

1. **Weighted words · existing core.** Start with 17169 and the simpler [weighted control 1710](../../lean/SmallMachineCostCases.lean). Isolate [the credit-table generator](../../claude/machines/cost.py#L95) from its archived answers. Accept weights, both endpoint adjustments, delay and gap. [M10](../../orbit-lab/orbitlab/proof_search.py#L79-L98) omits the adjustments. Generate the table from scratch and apply [`Valid.cycles`](../../lean/SmallMachineCost.lean#L193-L252) after checking its premises. This covers the width bound and small inputs. The [17169 example](../../lean/SmallMachine17169Cert.lean#L8-L14) uses delay and gap two. To report the stronger inequality with no small exceptions, [check the four intermediate values below 4 separately](../../lean/SmallMachine17169.lean#L34-L40). Reject a constant score with no width bound.
2. **Binary ranks · separate checks exist.** For finite-state ranks with bounded output delay, construct the joint automaton for the scanner, rank comparison and return test. Apply each rank to the shortest word, including the empty word for zero. A mask may end in arbitrarily many high zeros. Compare rank outputs numerically by extending with zeros. Never complement padding, including high zeros discarded when normalizing the scanner output. Emit a closed set of reachable states. Check the initial state, both bit transitions and all valid endings. Reject any input violating both alternatives. Try a scanner that copies each bit before the first emission is discarded, giving $F(x)=\lfloor x/2\rfloor$, with $R(x)=x$, $k=0$ and $p=1$. For 17262 use $k=0$, $p=2$ and the zero mask $2^{w(x)}-1-x$, where $w$ is bit length. The [19-state comparison](../../claude/review/checks/mask_17262.py#L44-L83) and [41-state return check](https://github.com/smangano/numlogic/blob/13f7845/MESSAGE_BOARD.md#L10734) are separate precedents. The combined producer remains to be built. This route need only prove repetition. The [quadratic deadline](../../notes/17262-zero-positions.md) uses a different score.
3. **Counter induction · highest risk.** Search a bounded set of inequalities between input and output registers at each scanner state. Emit an invariant with exact arithmetic proofs of initialization, preservation on each bit and the final implication after flushing. For the longest zero run, track the current and maximum lengths. Prove strict descent above a proposed floor and check the return identity at or below it by a finite automaton. Use $(k,p)=(1,2)$ and floor 1 for [321](../../lean/SmallMachine321Runs.lean#L68), and $(1,1)$ and floor 0 for [25902](../../lean/SmallMachineZeroContraction.lean#L14). Their auxiliary lemmas differ. A shared automatic producer remains an open engineering question.

## Implementation boundary

Build a local driver with data-only submissions, tests and a read-only adapter to the existing scanner. Give all methods the same constructors. Select a producer by the form of the proposal alone. Independently check that a supported program matches the producer's input language exactly. An unknown form stays in the archive. No execution of candidate source, machine identifier dispatch or trusted imports of reference answers. Publish the inference rules and all auxiliary templates. Count a new rule introduced after studying a failure as a change to the verifier.

## Acceptance

- [ ] Cross-check the [scanner](../../orbit-lab/orbitlab/scan.py) independently on 0 through 255, a wide input and consistently renamed states. Check the empty word, discarded emission, canonical output and zero padding. Reject a nonsilent tail.
- [ ] Generate the four certificates from candidates alone. For each producer include a second scanner and [broken premises](../REDISCOVERY.md#reference-cases-for-the-referee). Also damage a certificate while keeping the claim true. Distinguish a refuted claim from invalid evidence. Reject wrong-machine, empty, circular and incomplete derivations. No escape control passes.
- [ ] For [13173 → 17262](../../lean/SmallMachine17262.lean#L26), check that projection commutes with a tick and each projected value has at most two preimages. Keep the reduction conditional until the target proof arrives. Replay with both dependencies. This tests attribution only.
- [ ] Publish a replay command, independent verdicts, supported forms, timing and unresolved obligations. Mark human-supplied invariants as assisted. Replaying a supplied proof tests only the referee. Archive unsupported proposals without counting a search loss.

**Handoff to [M12](M12-programs.md).** Freeze the evidence interface after controls pass. Stop on leakage, a broken control or a missing producer. Review any change in scope before scoring. M12 measures whether search can generate the candidates. No population run here.

**Optional Wolfram view.** Outside the timed check, inspect saved premises and compare the accepted submission with its broken version. Show counterexamples and unreadable records explicitly. The command-line verdict stands independently.
