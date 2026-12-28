# M15 · The search found the reader and then lost ground

[Experiment freeze](https://github.com/smangano/numlogic/commit/02e8868) · [Report](../examples/m15/procedures/report.json) · [Proposal counts](../examples/m15/procedures/histograms.json) · [Wolfram inspector](../wolfram/M15Procedures.nb) · [Design history](M15-13814.md) · [Prior art](../../PRIOR_ART.md#proof-attempts-as-input-to-m15)

**On this experiment, selection made the search less reliable than fresh random draws.** All eight evolutionary populations found the useful bit-position reader. Only two turned it into a proof. Fresh random programs, directed construction and the informed control each succeeded on all eight presentations. This contradicts the [forecast](../protocol/m15.json) that only the informed method would succeed.

The task was to finish **one known argument** about scanner 13814. A presentation changes state names, block order and the stream of examples. It does not change the theorem. Repeating the same directed solution eight times is one method working under eight presentations.

| Method | Proofs | Median CPU seconds per run, misses included | Total CPU seconds | Programs tried | Price tables submitted |
|---|---:|---:|---:|---:|---:|
| Informed deterministic | 8/8 | 0.66 | 5.28 | 2,960 | 48 |
| Directed construction | 8/8 | 1.42 | 11.42 | 699,632 | 40 |
| Fresh random | 8/8 | 11.42 | 114.99 | 1,437,336 | 1,399 |
| Evolution | 2/8 | 114.00 | 857.34 | 371,834 | 120,282 |

Each slot ended on the first proof, a finite proposal limit, or a CPU guard at 114 seconds with six seconds reserved for finishing the current attempt, checking and closing the log. The hard budget was 120 seconds per slot, including setup and waited Lean children. The measured worker time ends just before writing the summary JSON. Building the shared verifier, calibration, controller overhead and subsequent independent rechecks are separate. A single program can submit two tables. A count of submissions includes repeats.

## What Lean actually proved

At a fixed low-bit boundary, a state is a phase and a finite natural number. One link waits any finite number of ticks (possibly zero), then removes any one legal block. The [public goal](../../lean/M15Removal.lean) says there is no infinite chain of these links, from **any** initial state. An infinite sequence of ticks without removals is allowed.

The supplied mathematics is substantial. The existing [shared frame lemmas](../../lean/SmallMachine13814Frame.lean) establish eventual entry into a small region, closure, and how a marked position moves there. The [checker](../../lean/M15Price.lean) asks for a nonnegative integer price for each row of this system. Each price must pay for any increase in the position. Writing $s$ for a row, $s'$ for its successor and $h$ for the actual position, the condition is

$$
h' + p(s') \le h + p(s).
$$

This holds on all 120 applicable rows or the proof fails. A rise from residue nine to zero still costs one. Positions along the tail are bounded above by their initial position plus the initial price. The finite prefix has a maximum. The [removal lemma](../../lean/M15Removal.lean) combines this bound with persistence, a nonincreasing counter and positive gain on restoring an uncharged block. Infinitely many removals would contradict the bound. The checker imports neither the old 9-to-15-tick calculation nor the old boundedness or termination theorem.

**Each win supplies the missing numerical certificate.** The kernel checks a generated theorem with conclusion `M15.NoInfiniteRemovals` using `decide +kernel` for the finite inequalities. The winning programs did not have to invent the region, its entry proof or the induction. The everyday scanner conclusion, including entry into a periodic orbit, was [already established separately](../../notes/13814-termination.md). This trial cannot establish autonomous rediscovery of that proof.

## How the search got there

All four methods started with the same scanner, its phase and removal rules, the executable counter and empty local history P. [Exact finite products](../oel/m15check.py) establish the effects of the two removal rules and the counter inequality for a tick. Programs can query the split. They can reuse the first helper with verified restoration gain and the first with verified unit motion on equal-cost ticks. These are limited queries. The full proof-history language in the original design was not implemented.

[Each program](../oel/m15program.py) selects a reader, builds a periodic comparison word from rule blocks, edits it, folds the differences, proposes a small region and partitions signed transitions. On a finite sample the [driver](../oel/m15trial.py) tries to solve the resulting difference inequalities. An observed positive cycle rejects that attempt. Otherwise a [private adapter](../oel/m15proof.py) reads its proposed prices on the fixed proof coordinates, filling missing entries with zero. The kernel verifies the result against the true transition law. This can certify prices even if a proposed sample region is inaccurate. The intermediate readings themselves receive no blanket theorem status.

A successful reader locates the first zero whose position plus phase is odd, counting high zeros. Suppose the reader returns 8 and agreement with the proposed word stops after 7 cells. The program can describe the agreement by its length, 7, or by how much remains, 1. The latter is the quantity in the known proof. The search has access to both choices. The common grammar and checker reflect that proof. The informed strategy goes further and fixes this choice in advance.

### What the evolutionary objective rewarded

All methods may reuse earlier results. Fresh random search samples programs independently of the population. Directed search enumerates by cost and prunes failed reader prefixes. Evolution uses a population of 64, tournaments of five, typed edits and crossover, removing the oldest member. One in eight later draws is fresh. The [fitness levels](../protocol/m15.json) reward gains, verified motion, a promising sample region, then a feasible sampled price table. Only a kernel proof ends a slot successfully.

There is a measurable failure mode. The highest intermediate score was easy to obtain with a comparison that seldom led to a proof. A program could score well by solving the inequalities on the graph it constructed, even if the resulting prices failed on the actual graph.

| Program count, pooled over eight presentations | Evolution | Fresh random |
|---|---:|---:|
| All proposals | 371,834 | 1,437,336 |
| Reached a sampled price table or a proof | 89,400 | 1,319 |
| Of those, used the remaining distance to the first mismatch on equal-cost ticks | 25 | 39 |
| Proofs | 2 | 8 |

These counts come from [the recorded histograms](../examples/m15/procedures/histograms.json). The last feature is `first.True.flat`, identified retrospectively. It occurs in every winning program. Selection produced many more high-scoring programs, yet fewer with that feature. The search also spent much more time building graphs. Rejected and repeated programs were cheaper. The figures describe the behavior of the frozen implementation. They do not isolate the causal effect of one fitness component, prove that selection generally hurts, or establish how the methods would compare on a new machine.
## What was different in the proofs?

The 26 successful proposals yield two arrays of 240 numbers. **They agree on every one of the 120 applicable rows.** Some random programs used height modulo five. For a given phase, the parity of height is already fixed. Of residues $r$ and $r+5$ modulo ten, exactly one has that parity. Hence the shorter period by itself gives no new mathematics. The largest price on an applicable row was seven. This bounds any further rise **after entry into the reduced region**, relative to the height at entry. It says nothing about how high the orbit can climb beforehand.

The two evolutionary wins came on presentations 0 and 1, at attempts 46,831 and 49,916. In separate clean runs the driver withheld the winning reader tuple even if the program tried to construct it again. Neither rerun succeeded. This is a stronger intervention than deleting one stored lemma. It cannot show that proof history caused either win. The 32 main runs used 989.03 CPU seconds. The two extra runs used 228.02. Combined use was **1,217.06 of 4,800 CPU seconds**. The controller ran for 273.67 seconds on the 32-core Studio with up to 24 workers.

**Decision.** Retain checked helpers and the counterexample to our fitness rule. The count of locally feasible tables is a poor guide to closing this problem. Use the cheaper directed procedure as the baseline for any later comparison. No scaling, transfer to 40338 or run on an open machine follows from this test. A future proposal should explain how to distinguish a locally convenient graph from one that captures all necessary transitions without giving away the known proof.

## Reproduce and inspect

Run these commands from the repository root. The [default certificate](../../lean/M15Certificate.lean) is the first evolutionary presentation. To see the signed inequalities interactively, open [M15Procedures.nb](../wolfram/M15Procedures.nb) and evaluate the notebook.

```sh
lake build --wfail M15Certificate
lake env leanchecker -v M15Certificate M15Price M15Removal SmallMachine13814Frame
cd orbit-evolution-lab
python3 -B -m unittest discover -s tests -p 'test_m15*.py'
python3 -B audit_m15.py --programs
python3 -B m15.py --source evolution 0
```

[The audit](../audit_m15.py) checks the report against the [freeze](../protocol/m15.json), regenerates prices from saved signed graphs and sends each distinct table to Lean. With `--programs` it also replays each winning proposal after resolving its helper. This verifies the final step independently of search order. No search is needed to check the theorem.

For a separate reproduction of the entire experiment, use a **new output directory**. CPython 3.15.2 and Lean 4.29.0 were used. CPU-dependent stopping means different machines can visit different numbers of proposals. Do not replace the archived run.

```sh
python3 -B m15.py --run runs/reproduction --jobs 24
python3 -B audit_m15.py --report runs/reproduction/report.json \
  --events runs/reproduction --histograms runs/reproduction/histograms.json
```

Each compressed local tape records the program, parents, guidance level, outcome and evidence summary for every attempt. The repository contains digests, counts, selected proof history, winning procedures and all submitted winning prices. The raw tapes are local under `runs/m15-02e8868`. All 34 digests and outcome counts were checked against those tapes. The [Wolfram reader](../wolfram/README.md#m15-proof-history-inspector) additionally recomputes the finite inequalities from the scanner rules. It cannot verify the unbounded-time part of the proof.
