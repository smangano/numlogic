# M12 fixed searches

[Calibration](milestones/M12-programs.md) · [Paired trial](REDISCOVERY.md#proposed-paired-trial) · [Driver](oel/fixed.py) · [Controls](tests/test_fixed.py)

This comparator gives three existing techniques one CPU allowance. It accepts only six transition rows and a budget in seconds. No archive, machine identifier, reference solution or learned library enters the search.

## Frozen order

Use [the M10 search grid](../orbit-lab/orbitlab/proof_search.py#L71-L90) in this order. Every method uses the same scanner convention as [M11](REFEREE.md#data-contract-version-1).

| Positions | Method | Order |
|---|---|---|
| 1–2 | Width | Delay 3, gaps 3 then 4, width floor 6 |
| 3–5 | Corrected width | Stack depths 1, 3, 5 |
| 6–545 | Weighted words | Delay 0–2, gap 1–2, history 1–2, then all price lists of length 2 raised to the history, entries 1–3 in lexicographic order. Both endpoint lists are empty and the extra allowance is zero. |

Each attempt gets whatever time remains. Stop at the first independently checked success, the deadline or the end of the grid. A search that reaches the end leaves the machine open. It establishes only that these attempts failed.

## What a positive result checks

**Width.** The [original test](../claude/machines/prove.py#L1-L46) asks whether the width of $F^{3+k}(x)$ is at most the larger of 6 and the width of $F^3(x)$. This bounds each orbit by applying the inequality separately to each time class modulo $k$ after the delay. M12 checks this exact inequality using [M11 finite products](PRODUCTS.md). Buffer the earlier output by $k$ positions. A one above the first six positions in the later output sets a violation flag when the matching earlier bit is zero. A one in the earlier output clears it, including when both bits are one. The flag after flushing therefore detects a strictly larger width above the floor. The referee checks both branches, all legal endpoints including zero and the complete reachable table.

**Corrected width.** The [generic part of Claude's generator](../claude/machines/width_credit.py#L19-L86) infers a nonnegative charge for each end state of an automaton reading the input. We keep the automaton before minimization. To infer charges, build a stack of scans of the chosen depth. A new layer starts one bit later than its predecessor. Use longest paths to solve the constraints below. A positive cycle rules out charges on this automaton only.

For an encoding of length $n$, including any high zero padding, its cost is $n$ plus its final charge. The Python referee checks the finite premises of [SmallMachineCredit.Good](../lean/SmallMachineCredit.lean#L34-L49) directly. For each nonempty prefix, the certificate tracks the scanner and the automaton states $u,v$ reached by the input and retained output respectively. Check both possible first bits with an empty retained output, then closure under each bit. At a stop, append the shortest flush of length $m$ to the output, leaving state $v'$. Check

$$m + r(v') \le 1 + r(u).$$

The one on the right accounts for the discarded first emission. Thus some encoding of the next value costs no more. The empty encoding represents zero, so the cost of any fixed encoding of $F(0)$ provides a second bound. The larger of that bound and the initial cost bounds the orbit. The [general argument](../lean/SmallMachineCredit.lean#L75-L112) is in Lean. M12 labels this particular replay **finite**, since Python checks the table.

**Weighted words.** Use [M11 credit generation and Lean kernel replay](WEIGHTED.md) without changing either. Each of the three checks runs in a fresh process for a proposed success. Width and corrected width have separate certificate formats internal to the fixed comparator. They confer no additional proof language on the program search.

## Replay and timing

From this directory, run `python3 -B -m unittest discover -s tests -p test_fixed.py -v`. The controls include halving, corrected width on 2574, a weighted proof on 2457, two escape controls, damaged evidence and a simulated overrun.

In Python, call `oel.fixed.search(rows, budget)` in a dedicated worker. Pass the last successful attempt to `oel.fixed.replay(rows, attempt)` to check its evidence again. The latter returns `finite` or `lean` and rejects damaged proof data. The returned timing fields charge process CPU and reaped child CPU, including check startup and Lean builds. In timed M12 calibration only, all methods share the [same prebuilt dependencies](WEIGHTED.md). The generic build is charged separately and each new claim is checked afresh. Grid generation, certificate generation and checking are timed separately. There is no independent sampling or library phase. M11's internal search for a counterexample on a failed weighted attempt counts as production. A running operation may finish late. Report the overrun, retain its evidence and give it no credit. Tool failures stop the measurement.
