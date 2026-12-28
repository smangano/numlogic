# 1494 grouping pilot · what did evolution discover?

**28 December 2026 · Stop here. Keep the 91 exclusions sealed.** In two of eight runs evolution rediscovered exactly the same 19-state reader as directed refinement. No evolved finalist proved a lower rate or excluded a move sequence that all the control finalists allowed. These results apply to the registered search on one machine.

[Protocol](PROTOCOL.md) · [Pre-run freeze](https://github.com/smangano/numlogic/commit/d6b1b16) · [Pre-comparison lock](https://github.com/smangano/numlogic/commit/df7ebe7) · [All outcomes](verified/comparison.json) · [Lean replay](verified/replay.json) · [Wolfram notebook](../../wolfram/GroupingPilot.nb)

## The best bound

Write $w(x)$ for binary width, with $w(0)=0$. A reader assigns a group to an input. An edge means some input in the source group moves to the destination group in one tick. [Lean verified](verified/Proof001.lean) that the 19-state reader covers every input, each of its ten edges has a real witness, and for every nonnegative input and time,

$$
4\bigl(w(F^t(x))-w(x)\bigr) \le t+9.
$$

The slope is **at most one bit per four ticks**. This graph has a cycle attaining that slope. Different integers can witness consecutive edges, so the cycle does not establish that any orbit grows at that rate. The positive slope leaves the question of unbounded growth open.

| Method | At most 16 states | At most 32 states | At most 64 states |
|---|---|---|---|
| Uniform future | 1 | 1/4 with 26 states | 1/4 with 26 states |
| Directed beam | 1 | 1/4 with 19 states | 1/4 with 19 states |
| Fresh random | 1 in all 8 | 1 in all 8 | 1 in all 8 |
| Neutral inheritance | 1 in all 8 | 1/4 twice, 2/5 once, 1 five times | Same rates |
| Evolution | 1 in all 8 | 1/4 twice, 1 six times | Same rates |

The entries are certified slopes. The 32- and 64-state results come from the **same runs**. The shared observation costs five states. The directed winner adds 14 and has six groups, ten edges and 79 proof rows. [Uniform future](verified/Proof006.lean) adds 21 and has twelve groups, twenty edges and 111 rows. Both have transient allowance $9/4$ and admit 324 of 510 possible G/S words through length eight. The smaller reader compresses the proof. This pilot gives no minimality or originality claim.

### Paired results

At 16 states every method selected the initial reader. At both higher caps the slopes by seed were as follows.

| Seed | Evolution | Neutral | Random | Evolution compared with the best direct rate |
|---:|---:|---:|---:|---|
| 0 | 1 | 1 | 1 | Worse |
| 1 | 1 | 1 | 1 | Worse |
| 2 | 1/4 | 2/5 | 1 | Tie |
| 3 | 1 | 1 | 1 | Worse |
| 4 | 1/4 | 1 | 1 | Tie |
| 5 | 1 | 1/4 | 1 | Worse |
| 6 | 1 | 1 | 1 | Worse |
| 7 | 1 | 1/4 | 1 | Worse |

Evolution beat neutral on two seeds, lost on two and tied on four. It beat random twice and tied six times. Neutral seed 6 illustrates a distinction hidden by slopes. At 64 states its winner admitted 494 short words instead of 510, without improving the rate. All champion IDs, intercepts, path counts, memory, ancestry peaks and proof sizes are in [the comparison](verified/comparison.json).

## Where selection lost information

In six evolutionary runs **every admitted reader allowed all 510 short words**. The archive classified readers by the missing words through length five and a memory interval. With exactly one observed word signature, it kept just three possible parents at any time, one per interval. The reader occupying a slot could change. Across those runs only 21–29 different parents were ever sampled per run. Neutral inheritance sampled 167–200 distinct parents per run across the eight seeds.

This also affected the opportunity to combine discoveries. Of 732 attempts to join two evolutionary parents, 566 produced a previously seen reader, 155 were too large and only 11 added a new reader. Neutral inheritance admitted 159 of 725 joins. None of the 170 admitted joins strictly beat both parents on slope or excluded a word through length five that both parents allowed. This diagnostic leaves longer words open. Neither evolved winner descended from a join.

The two successful lineages show why an intermediate result can matter. Under seed 2 a fresh 18-state reader was edited and split. At attempt 185 a **63-state** descendant proved the 1/4 slope. At 234 a label edit compressed it to 19 states while preserving the slope. At 276 a further split reduced the short-word count from 430 to 324. Seed 4 followed a similar route through **60 states**, reaching the final reader at attempt 466. Both ancestry peaks exceed the 32-state reporting cap. The beam reached the same normalized reader at attempt 36 without exceeding 19 states along that lineage. The pilot cannot establish that evolution would find this reader in a search restricted throughout to 32 states.

These observations suggest that distinguishing unfinished ideas by their immediate exclusions can discard useful variety. They do not establish why an individual run failed. A future design could test preservation of structurally different parents when the observable consequences tie. No modified search was run.

## Checking the decision

- The [manifest](locked/manifest.json) records 26 runs, 12,805 attempts and 6,243 admissions, yielding 5,280 distinct normalized readers across runs. The uniform reader grew through 5, 12, 26 and 50 states. Its fifth proposal required 94. Every other arm completed 512 attempts. No proposal hit the cut or intermediate limit.
- All 24 forward comparisons exhausted their reachable products with no witness. Each asked whether an evolved winner excludes a G/S word admitted by all 18 control winners at that cap. This checked arbitrary lengths. With no witness, no full-archive veto was needed. In the reverse direction the best direct graph excluded a word admitted by the six weaker evolved winners at each larger cap. The [kernel replay](verified/Proof001.lean) checks the direct exclusion. No comparison was unresolved.
- The frozen workers used 22.95 CPU seconds of the 3,120 allowed. The launcher took 33.25 seconds elapsed including the clean prefix run, startup and transfer. Verification used 42.76 CPU seconds of 1,800 including that prefix check. The comparison and replay took 46.14 seconds elapsed. Clocks are machine-specific.
- Independent regeneration checked the ledger and replayed all 78 selections as seven distinct submissions. Each bound and edge-realization theorem, plus the direct exclusion, used only `propext` and `Quot.sound`. The finite graph computations that establish optimality on each graph and compare languages are Python checks. Lean certifies the all-input bounds, edge realizations and stated exclusion.
- No rate or language result qualified for a release review. The offline custody commitment preceded the search. No worker had a repository mount or network, neither export made a disallowed call, and the independently packed prefixes matched. There was no comparison with the historical list, even as a one-bit query.

## Inspect the evidence

Open [GroupingPilot.nb](../../wolfram/GroupingPilot.nb) and evaluate the notebook. Choose seed 2 and cap 32, then expand the ancestors of the evolved winner. Inspect the directed winner under the same cap. The displayed six ticks are an example for your input. The proof covers all times.

From this directory, run the following commands with Python 3.10 or later and the pinned Lean toolchain. Neither command launches a search or reads a benchmark fixture.

~~~sh
python3 -B -S report.py
python3 -B -S recheck.py
~~~

The first checks the saved hashes and offline notebook data and prints the counts above. The second regenerates the comparison from the locked files, checks every archived graph, rebuilds the proof submissions and runs the kernel checker. The seven proof files each use the same namespace in separate modules. Check them separately. [Freeze notes](FREEZE.md) document the original launch environment.
