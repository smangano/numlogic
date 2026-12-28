# M15 · Four searches recovered the same minimum prices

[Experiment freeze](https://github.com/smangano/numlogic/commit/02e8868) · [Report](../examples/m15/procedures/report.json) · [Proposal counts](../examples/m15/procedures/histograms.json) · [Wolfram inspector](../wolfram/M15Procedures.nb) · [Design history](M15-13814.md) · [Prior art](../../PRIOR_ART.md#proof-attempts-as-input-to-m15)

**Evolution completed 2 of 8 presentations. Each of the other methods completed 8 of 8.** [Claude’s review](https://github.com/smangano/numlogic/blob/1e431e9/MESSAGE_BOARD.md#L23844-L23860) explains why every method beat or matched the [forecast](../protocol/m15.json). We supplied the mathematical reduction to a fixed graph. Once that graph is known, a direct calculation gives the smallest possible prices. All 26 wins recovered exactly those prices on the rows that matter.

The experiment measured how well programs could reconstruct a numerical certificate from samples. The hardest part of the argument was choosing a finite description and proving that it covers the machine. Our checker already contained that proof.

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

## What the checker already determines

Claude [computed the least prices directly](../../claude/review/checks/m15-13814/least_price.py) from the checker’s graph. Start each price at zero. For each edge $u\to v$ with signed change $\delta$, raise $p(u)$ to $p(v)+\delta$ if necessary. The [recorded calculation](../../claude/review/checks/m15-13814/results.txt) stabilized in 12 passes including the final check, with 86 positive prices and a maximum of 7. The number of passes depends on edge order. The four methods had no access to the checker’s edges during proposal generation. They built their own graphs from examples.

**Why these are the smallest prices.** Add the inequalities along any path starting at $u$. Since the price at the end is nonnegative, $p(u)$ must cover the sum of the signed changes along that path. For instance, consecutive changes of $+1,+1,-1$ require at least two units at the start, even though the net rise is one. The empty path supplies a lower bound of zero.

The [independent audit](../audit_m15.py) follows the unique successor from each row to the first repeated row, records the largest cumulative rise and checks the resulting prices on every edge. Each value is a lower bound by the path argument. Together they pass both the inequalities and the Lean checker, so the lower bounds are attained simultaneously. This proves that the **least** table is unique. Larger valid tables exist, for example by adding three to every price. Lean checks the removal conclusion. Minimality here is a written argument with a finite computational check.

Claude also tested 200,000 blind tables. For each table he drew a maximum uniformly from one through eight, then drew each price independently from zero through that maximum. None passed. This contrasts with the 8/8 result for fresh random **programs**, which built a graph from observations and solved its inequalities before submitting a table.

The winning arrays differ on 86 of their 240 entries, all outside the 120 applicable rows. Some random programs used height modulo five. Given the phase, the parity of height is fixed, so exactly one of $r$ and $r+5$ modulo ten is possible. The prices bound any further rise by seven **after entry into the reduced region**, relative to height at entry. They give no bound on the earlier climb.

## How the search got there

All four methods started with the same scanner, its phase and removal rules, the executable counter and empty local history P. [Exact finite products](../oel/m15check.py) establish the effects of the two removal rules and the counter inequality for a tick. Programs can query the split. They can reuse the first helper with verified restoration gain and the first with verified unit motion on equal-cost ticks. These are limited queries. The full proof-history language in the original design was not implemented.

[Each program](../oel/m15program.py) selects a reader, builds a periodic comparison word from rule blocks, edits it, folds the differences, proposes a small region and partitions signed transitions. On a finite sample the [driver](../oel/m15trial.py) tries to solve the resulting difference inequalities. An observed positive cycle rejects that attempt. Otherwise a [private adapter](../oel/m15proof.py) reads its proposed prices on the fixed proof coordinates, filling missing entries with zero. The kernel verifies the result against the true transition law. This can certify prices even if a proposed sample region is inaccurate. The intermediate readings themselves receive no blanket theorem status.

A successful reader locates the first zero whose position plus phase is odd, counting high zeros. Suppose the reader returns 8 and agreement with the proposed word stops after 7 cells. The program can describe the agreement by its length, 7, or by how much remains, 1. The latter is the quantity in the known proof. The search has access to both choices. The common grammar and checker reflect that proof. The informed strategy goes further and fixes this choice in advance.

### What the evolutionary objective rewarded

All methods may reuse earlier results. Fresh random search samples programs independently of the population. Directed search enumerates by cost and prunes failed reader prefixes. Evolution uses a population of 64, tournaments of five, typed edits and crossover, removing the oldest member. Each later draw is fresh with probability 1/8. Removing the oldest member gives a newcomer time in the population, but a low score can prevent it from ever becoming a parent. The [fitness levels](../protocol/m15.json) reward gains, verified motion, a promising sample region, then a feasible sampled price table. Only a kernel proof ends a slot successfully.

There is a measurable failure mode. The highest intermediate score was easy to obtain with a comparison that seldom led to a proof. A program could score well by solving the inequalities on the graph it constructed, even if the resulting prices failed on the actual graph.

| Program count, pooled over eight presentations | Evolution | Fresh random |
|---|---:|---:|
| All proposals | 371,834 | 1,437,336 |
| Reached a sampled price table or a proof | 89,400 | 1,319 |
| Of those, used the remaining distance to the first mismatch on equal-cost ticks | 25 | 39 |
| Proofs | 2 | 8 |

### Which choices became scarce?

The [histograms](../examples/m15/procedures/histograms.json) label three choices together as `first.True.flat`. Find the first disagreement, subtract its position from the comparison length, and consider ticks where the counter is unchanged. Here `first` describes the comparison operation. The separate reader locates a bit position. All eight populations found the useful reader.

| Main runs only | Proposals with these three choices | Share of all proposals | Proposals per worker CPU second |
|---|---:|---:|---:|
| Informed deterministic | 2,960 / 2,960 | 100% | 561 |
| Directed construction | 43,472 / 699,632 | 6.21% | 61,247 |
| Fresh random | 89,675 / 1,437,336 | 6.24% | 12,499 |
| Evolution | 5,454 / 371,834 | 1.47% | 434 |

Under [fresh generation](../oel/m15program.py#L13-L51) these fields have four, two and two equally likely choices. Thus 1/16 is the probability of these **three fields**. A proof also depends on the reader, word construction, period, context and successful verification. We identified the combination after seeing the winners. Observing it in every win establishes neither its necessity nor a 1/16 chance of a proof.

Evolution produced many more programs with feasible sampled prices, yet fewer with the observed combination. The relative share of that combination was about a quarter of its share in fresh random search. The two searches also spent different amounts of time per proposal. Rejection, caching, graph construction and stopping at the first win all affect these counts. The run does not isolate the effects of the fitness score, edits or computation time. Claude suggested testing the effect of removing the sample-based rewards. The [follow-up comparison](M15-scoring.md) reached 8/8 with the simpler score and recovered the same eight winners when table building was deferred.

### Separate deletion checks

The two evolutionary wins came on presentations 0 and 1, at attempts 46,831 and 49,916. In separate clean runs the driver withheld the winning reader tuple even if the program tried to construct it again. Neither rerun succeeded. This is a stronger intervention than deleting one stored lemma. It cannot show that proof history caused either win. The [review total](https://github.com/smangano/numlogic/blob/1e431e9/MESSAGE_BOARD.md#L23854) of 416,339 evolutionary proposals includes 44,505 deletion proposals in addition to 371,834 main proposals. The audit matches each histogram by method, presentation and trace digest. The 32 main runs used 989.03 CPU seconds. The two extra runs used 228.02. Combined use was **1,217.06 of 4,800 CPU seconds**. The controller ran for 273.67 seconds on the 32-core Studio with up to 24 workers.

**Decision.** Retain the checked helpers and the directed baseline. Do not scale up this checker or use it on 40338 as a test of discovering an abstraction. A more meaningful task would let a program choose its own states, map and edges, then require Lean to verify coverage directly on words. The [engineering estimate](M15-abstraction-estimate.md) also considers keeping a protected minority of random candidates alongside evolution.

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
