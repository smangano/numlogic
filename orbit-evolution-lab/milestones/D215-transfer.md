# D2.15 · What transferred to a second theorem?

**The proof machinery transferred. None of the three mathematical steps did.** The unchanged D2.14 generator reproduced its price theorem exactly. Its only conclusion is a repeated value. It cannot express a divisibility conclusion. A hand-written extension supplies a clock argument, which Lean checked. The extension took more lines to write than the direct proof.

[Protocol and prior work](D215-protocol.md) · [Full record](../examples/d2/d215/report.json) · [Interactive comparison](../wolfram/D215Transfer.nb) · [Proof emitted by the extension](../examples/d2/d215/D215Clock.lean)

## Two statements, opposite uses of repetition

* **Price.** Under positive bit charges and nonincrease every $g>0$ ticks, prove that two values of the sequence coincide. [D2.14](D214-rediscovery.md) supplied the form of this argument.
* **Clock.** A label starts below $g$ and advances by one modulo $g$ at each of the first $n$ steps. Given a return to the initial value at step $n$, prove $g$ divides $n$. This is the arithmetic core of [OELClock.Valid.return_dvd](../lean/OELClock.lean#L155-L165). On a scanner the law may have a guard. Each of those $n$ steps must satisfy it. A clock alone gives no guarantee of a return.

For example, start at label 2 on a clock with three positions. The labels at times 0 through 6 are 2, 0, 1, 2, 0, 1, 2. The label at time 5 is 1. A return to the initial value at that time would require its label to be both 1 and 2. At time 6 the labels agree, so the clock permits a return. It does not force one. Try those times under **Clock** in the notebook.

## What Lean did without our proof scripts

The [runner](../oel/d215stock.py) supplied each statement to five tactics separately, with a fresh Lean directory each time. Both targets were also tested with the five elementary D2.14 lemmas available by import. We gave no hints about which lemmas to apply. The last three trials explicitly specified each top-level natural number as an induction variable, then used grind.

| Context | Price proved | Clock proved |
|---|---:|---:|
| Std only | 0/5 | 0/5 |
| Std with D214Base imported | 0/5 | 0/5 |
| Explicit induction and grind | 0/1 | 0/2 |

All 23 target attempts left goals open. None reached a recorded resource limit. All five tactics proved the positive control and left the false control open. The positive control simply repeats a premise. It checks that the pipeline accepts a proof, without measuring how much the tactic can do. The [pre-target calibration correction](D215-protocol.md) used two Lean workers after one worker stalled on a false control. The final comparison used the same settings throughout.

These are **two** theorems. The tactics overlap and the results are not independent trials. A miss does not establish intrinsic difficulty. Importing a lemma does not mean a tactic tried it. [Zhu et al., Tables 2 and 3](https://arxiv.org/pdf/2506.07477#page=8) distinguish making premises available, selecting relevant ones and supplying the premises used by a reference proof. We tested the first of those conditions with stock Lean only. A larger library, hints, a hammer or a different proof search could change the result.

## What the generator needed us to write

The [audit](../oel/d215.py) pins the original generator, library and price proof. It regenerates the latter in an isolated Python process. In [the frozen source](https://github.com/smangano/numlogic/blob/c3d5e3e9/orbit-evolution-lab/oel/d214search.py#L206-L241), the goal and the conclusion are fixed. All three surviving settings have the same existential conclusion. Thus the clock is **unsupported** before proof search begins. This differs from a tactic receiving the correct statement and leaving it open.

| Checked source | Physical lines | UTF-8 bytes |
|---|---:|---:|
| [Direct clock proof](../lean/D215Direct.lean) | 15 | 627 |
| [Extension keeping both theorems available](../oel/d215clock.py) | 39 | 1,370 |

The second row includes the selector, statement, three rule definitions, Lean scripts, imports and formatting. We changed zero lines of the frozen files. The comparison includes blank lines and counts every added line in the extension. No new supporting library was required. Neither count includes the test harness, report or viewer. The direct proof solves only the clock goal. The extension also has to speak the generator's interface. These sizes describe one implementation, including its overhead. They are not a lower bound on work or a measure of mathematical difficulty.

The shared code records dependencies and puts the proof in order. For the clock we supplied all three steps by adapting the existing argument.

1. Induct to express the phase at tick $i$ as the starting phase plus $i$, reduced modulo $g$.
2. Substitute the return at $n$ to get equal phases.
3. Use division with remainder and cancel the initial phase to prove divisibility.

The generated price proof still uses all 11 old steps. None occurs in the clock derivation. The kernel verified both the direct and emitted clock proofs against the same requested type. The lab checks the axioms and replays successful modules with leanchecker. The archived output is data for comparison.

## Decision

Stop adding theorem-specific templates as evidence for discovery. This experiment exposes a precise problem for the next design. If the only output shape is an existential equality, no search budget or fitness function can produce a divisibility claim. A stronger test would freeze a language capable of stating both goals and withhold the intermediate facts and proof scripts. For example, could the same engine generate the finite bound in the first problem and the phase equation in the second? We did not run that test. The reserve remains sealed.

## Replay

Run in `orbit-evolution-lab` with the pinned Lean toolchain.

```sh
python3 -B -S d2.py transfer --check examples/d2/d215
python3 -B -S -m unittest discover -s tests -p 'test_d215.py' -v
WolframKernel -noinit -noprompt -script wolfram/D215TransferTest.wls
```

Use `--write NEW_DIRECTORY` to create a separate result. See the [notebook guide](../wolfram/README.md) for the three interactive views.
