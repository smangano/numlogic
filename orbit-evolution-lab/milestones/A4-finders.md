# Can a better search make A4 work?

[Wolfram notebook](../wolfram/A4Finders.nb) · [Protocol and inputs](../examples/d2/examiner/a4) · [Scored results](../examples/d2/examiner/a4/results.json) · [Previous experiment](Examiner-feedback.md)

**All three new agents found A4 proofs for both controls. None of the four searches found a graph for either target.** The fourth program, a comparison based on predicate refinement, proved 37550 and missed 321. The same Lean checker accepted all seven graphs that reached it. Coverage remains **24 of 30**. These results leave open whether a suitable certificate exists for either target.

The practical improvement was smaller evidence. On 321 the original finder used nine states and 327 integers. Cedar used four states and 181 integers. On 37550 the [original](../examples/d2/examiner/feedback/results.json) used five states and 234 integers. Iris kept five states and reduced the evidence to 168 integers. Here Cedar used four states but needed more simulation entries than Iris. **Counting states alone can miss part of the proof cost.** None of these sizes is claimed minimal.

## What a success would mean

A4 was written in a fresh session in [PR #181](https://github.com/smangano/numlogic/pull/181). Its original search proved nine controls. Both of the new targets already have individual proofs. A successful application would extend OEL's shared portfolio of 24 out of 30 public machines. This is an engineering test on two named targets. It does not measure blind discovery.

The proof compares two orbits. Start $x_0$ anywhere and $y_0=\lfloor x_0/2\rfloor$. Apply the same machine once to each on every tick. A finite graph reads pairs of binary digits from the low end. It must accept all these starts, preserve the relation when both numbers advance, and guarantee

$$
x_t \le B(0) + M y_t.
$$

Then a bound for the smaller starting value gives a bound for the larger by induction. The certificate also supplies a closed set for the orbit of zero. The [original Lean theorem](../examples/d2/examiner/feedback/A4-rule-3.txt), including the Boolean check and all its conventions, stays fixed. We pin both the submitted bytes and the digest of the proof terms reconstructed by the examiner.

[Claude’s review](https://github.com/smangano/numlogic/commit/bd58442b) found a largest observed excess of 15 bits for both targets in samples reaching 64-bit **starting inputs**. That is evidence about the sample. Neither those measurements nor a uniform bound on the difference of widths alone would construct the graph and the simultaneous simulation required by A4. Raising the old finder's limit from 54 to 600 states did not find a proof either.

## Results

Times give seconds spent searching, excluding compilation, conversion and Lean. A miss means the finder returned no graph. Each control entry with a proof is an independent application of the same theorem.

| Search | 13820 | 40554 | 37550 · control | 321 · control |
|---|---:|---:|---:|---:|
| [Iris](../examples/d2/examiner/a4/iris.cpp) | Miss · 6.769 | Miss · 6.400 | Proof · 0.013 | Proof · 0.022 |
| [Cedar](../examples/d2/examiner/a4/cedar.cpp) | Miss · 7.051 | Miss · 9.734 | Proof · 0.026 | Proof · 0.014 |
| [Mica](../examples/d2/examiner/a4/mica.cpp) | Miss · 1.513 | Miss · 1.410 | Proof · 0.013 | Proof · 0.013 |
| [Predicates](../examples/d2/examiner/a4/predicates.cpp) | Miss · 2.435 | Miss · 5.213 | Proof · 0.030 | Miss · 12.203 |

| Search | Machine | States | Edges | Simulation rows | Integers | $B(0)$ | $M$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Iris | 37550 | 5 | 13 | 20 | 168 | 1 | 2 |
| Iris | 321 | 5 | 20 | 25 | 218 | 3 | 6 |
| Cedar | 37550 | 4 | 13 | 26 | 196 | 1 | 2 |
| Cedar | 321 | 4 | 15 | 22 | 181 | 3 | 7 |
| Mica | 37550 | 7 | 23 | 33 | 279 | 1 | 2 |
| Mica | 321 | 9 | 28 | 39 | 328 | 3 | 7 |
| Predicates | 37550 | 29 | 81 | 94 | 858 | 1 | 2 |

## What each search tried

* [Iris](../examples/d2/examiner/a4/iris.md) kept a pool of possible transitions and grew a sparse graph and its simulation together. Each extra edge creates obligations for earlier simulation choices. The program varied those choices, then tried to remove edges and merge states on successful graphs.
* [Cedar](../examples/d2/examiner/a4/cedar.md) used a Boolean solver to select edges, accepting states and matching transitions jointly. It estimated where to start from five steps of the unmerged graph. It allowed 5,000 conflicts per graph size, through 24 states with a 20-second internal deadline. An unfinished size gives no exclusion.
* [Mica](../examples/d2/examiner/a4/mica.md) tried lining up the next bit of the first orbit with the current bit of its partner. It also tried to undo bad merges by tracing long paths backwards and checking what a few future ticks could reveal. Its final checks use the required alignment.
* **Predicates** used a standard refinement method, detailed below. It remembers which specific endings must distinguish a pair of states.

## Where the searches stopped

No run reached the host time or memory cap. The programs ran out of options within their own search limits. There was no failed evidence conversion or Lean rejection.

* Iris generated 18 pools per target. All 18 on 13820 and 15 on 40554 stabilized. A stable pool still needs a choice of edges satisfying every simulation obligation. Iris found none.
* Cedar reached its conflict allowance at **every** size tried, 11–24 states on 13820 and 10–24 on 40554. This excludes no size.
* Mica's global two-tick check reached 61 states on both machines in round 28. Its two graphs had 2,509 and 2,545 edges, beyond its 2,400-edge guard. The reported 56-bit bound belongs to the merged graph. It gives no example of an actual pair with that width difference.
* Predicates learned 231 and 458 suffix tests before reaching 4,177 and 4,135 edges respectively. The graph alone then exceeded the row budget. The same problem occurred on 321, for which Cedar found a four-state proof. This gives a concrete example of how a failed search can mislead us.

**Decision.** Stop the comparison here. The most useful next check would be to establish whether the proposed width obstruction below is real. An independent review is pending. Simply increasing the time allowance would leave the internal stopping rules in place.

## How the comparison program refines its graph

The [predicate refinement program](../examples/d2/examiner/a4/predicates.cpp) starts with the graph for the exact relation between a number and its upper bits. In each round, take the union of the current language and its synchronized image. At the first bit pair, discard both emitted bits, as a tick of the machine requires. At the end of a word, feed two zeros to each scanner and append the two emitted pairs. This preserves the required interpretation of finite words.

The graph is compressed by grouping states with the same acceptance status, the same last position of a one along zero-partner paths within the first 64 steps, and the same answers to a growing set of suffix questions. A zero-partner path reads only zeros on the partner side. If it can still emit an input one at position $d$ on the other side, the state's price must be at least $2^d$. This follows by chaining A4's edge inequalities. The program starts looking for conflicts at $d=4$ as a refinement heuristic. It checks for a valid simulation before it discards a graph on this heuristic. Only $d \ge 63$ directly exceeds the integer allowance.

When a problematic word appears, trace it back through the earlier unions. The checker of this trace either finds the same word in the previous language or finds a predecessor whose image is the word. If the word is absent from the exact union just before a merge, add all its suffixes as tests and restart. Otherwise the program can raise the diagnostic threshold. It tries up to 256 starts, 60 rounds each, and stops on a graph larger than the row allowance or after crossing 4096 suffix tests. It independently looks for forward simulation. A simulation is a local response to every edge, a stronger obligation than relying on inclusion of accepted words. During development we also tried full sets of possible zero-prefix lengths, later conflict thresholds and extra short suffix predicates. We fixed one implementation before scoring.

This implements the idea behind [Bouajjani et al., Theorem 1, §§4.2–4.3](https://www.fit.vut.cz/person/vojnar/public/Publications/armc-sttt-12.pdf#page=9). The successive suffixes are the nonempty state languages of a singleton-word automaton, with acceptance recording the empty suffix. At a given exact input to the quotient, this preserves disjointness from the selected word. Restarting can change the input to later quotients. This provides no completeness guarantee for the trial.

## Checks that were common to all four programs

* The [brief](../examples/d2/examiner/a4/brief.md), [initial failure traces](../examples/d2/examiner/a4/traces.json) and stopping rule were committed in [ffae4630](https://github.com/smangano/numlogic/commit/ffae4630). I replayed the old graph operations with a [diagnostic loop](../examples/d2/examiner/a4/trace.txt). All eight settings per target stop inside expansion. Its failure signal covers running out of states and making no change.
* Three fresh sessions received the same materials with separate paths and no previous conversation. They could run local development checks on the four named machines and read Claude's public diagnostics. The comparison used a common native C++17 interface with a separate graph-to-evidence program. This differs from the earlier Lean-only finder environment. The 30 seconds apply to each compiled program on each table, separately from compilation, development and checking. Scores and timings cannot be compared as a speed test against #181. The host allowed 2 GiB for each search and the same limits again for conversion. Sources were [frozen before scoring](https://github.com/smangano/numlogic/commit/88b5aa049b04f7698499e7556ce0233de9186e18).
* The [converter](../oel/a4pack.py) computes the least nonnegative price for the zero-partner edges by propagating required lower bounds backwards. It chooses a multiplier satisfying the remaining edges and the orbit-of-zero check. It then removes impossible matches until the greatest simulation stabilizes, accounting for both flush bits. From this relation it chooses one match per obligation, reusing existing matches where possible. This is a deterministic selection, with no guarantee of the smallest evidence. Oversized evidence and proofs too expensive to verify earn no credit.
* A proof needs at most 4096 rows of at most 4096 integers each, 16384 integers in total, each of absolute value below $2^{63}$. The examiner checks the instance by kernel reduction and audits the proof axioms, then runs independent kernel replay. Each evidence process has 400 seconds and 13,000 MiB. Search misses, converter failures, resource limits and kernel rejections are distinct.

## An independent check on what the search is asking for

Suppose the current partner has width $w$, counting zero as width zero. It is less than $2^w$. The fixed format requires $B(0)$ and $M$ to be strictly less than $2^{63}$, so

$$
x_t \le B(0)+M y_t \le (2^{63}-1)(1+y_t) \le (2^{63}-1)2^w < 2^{w+63}.
$$

Thus a single correctly checked width difference of **64 or more** on a pair started in the prescribed way would exclude every A4 certificate **in this format**. Even that would leave larger coefficients open. [Khoussainov, Nies, Rubin and Stephan, Proposition 3.1](https://www.cs.auckland.ac.nz/~nies/papers_till_09/KhoussainovNiesEA_AutomaticStructuresRichnessLimitationsJOURNAL.pdf#page=5) give a general state-count bound for regular relations with finite output sets per input. The numerical threshold here follows from the coefficient limit directly.

[Cedar's development note](../examples/d2/examiner/a4/cedar.md#paused-diagnostic-unverified) suggests a way for structured inputs to escape a random sample. Start the partner with $t$ ones at the low end, followed by $n$ copies of the pair 0 then 1 in reading order. The first input is twice this value plus one. The following checks use ordinary integers and direct ticks. Both the Python test and Wolfram kernel compute the two widths at tick $t$.

| Machine | Low ones | Pairs | Width of first value | Width of partner | Difference |
|---|---:|---:|---:|---:|---:|
| 13820 | 2 | 5 | 15 | 11 | 4 |
| 13820 | 4 | 21 | 50 | 43 | 7 |
| 13820 | 6 | 85 | 178 | 171 | 7 |
| 13820 | 8 | 341 | 693 | 683 | 10 |
| 40554 | 2 | 6 | 16 | 13 | 3 |
| 40554 | 4 | 26 | 57 | 53 | 4 |
| 40554 | 6 | 106 | 221 | 213 | 8 |
| 40554 | 8 | 426 | 862 | 853 | 9 |

These checks do not cross 63. The proposed 64-tick calculation would use a starting value with **more than $2^{64}$ bits**, far beyond the 64-bit inputs in the prior sample. Its shortcut predicts that the threshold may be crossed. It still needs a justification for how a run of identical pairs advances the scanner states, how the two cuts line up after dropping output bits, and whether the number of trailing columns counted actually gives the width. We requested [independent review](https://github.com/smangano/numlogic/commit/71ee410e) and stopped there. This calculation is absent from the scored searches and has no proof credit.

## Reproduction

Open [A4Finders.nb](../wolfram/A4Finders.nb) and choose **Evaluation → Evaluate Notebook**. It checks the saved files and simulates paired orbits locally. The **Original finder** tab is the replay of the eight settings in the earlier test, separate from the four new programs. The **Evidence** tab shows the last stage reached, the log and any returned certificates. Lean code is displayed as text.

From `orbit-evolution-lab` with the [examiner prerequisites](Examiner.md) and a C++17 compiler, run

```sh
PYTHONPATH=tests python3 -B -S -m unittest test_exama4.Protocol
PYTHONPATH=tests OEL_EXAM_NATIVE=1 python3 -B -S -m unittest test_exama4.Replay
WolframKernel -noinit -noprompt -script wolfram/A4FindersTest.wls
mkdir -p runs
python3 -B -S -m oel.a4finders --run > runs/a4-replay.json
```

The first three commands check the archive, repeat the original failure traces and replay the successful proofs, and test the interface. The last one recompiles the four reviewed sources and runs the experiment. Resource limits can affect timing and results. No model access, spending or reserve access is needed.
