# Learning deadline proofs for 13815 and 40374

**24 December 2026. Both searches timed out in SAT.** Neither produced a proof or a starting seed that missed the specified return. Every proposed reader received a concrete correction. We replayed all 140 corrections independently. A timeout leaves the existence of a finite reader undecided.

| Result | [13815 trace](../results/learning-13815.jsonl) | [40374 trace](../results/learning-40374.jsonl) |
|---|---:|---:|
| Candidate readers | 77 | 63 |
| Largest candidate, before minimization | 129 | 92 |
| Largest after merging equivalent states | 120 | 90 |
| Failed syntax or initialization | 3 | 3 |
| Failed the terminal return condition | 45 | 36 |
| Passed both checks, failed one transition | **29** | **24** |
| Of those, both individual labels were open | 23 | 21 |
| Prefix expansions from unsatisfiable cores | 11 | 7 |
| Distinct words in the last table | 149,275 | 79,768 |
| One-tick implications in that table | 18,922 | 10,964 |

Maxima before and after minimization can come from different candidates. They measure the hypotheses actually built. They give neither an upper nor a lower bound on the size of a successful proof.

### Why the teacher rejected two large readers

* **13815, 505.64 seconds.** A 98-state reader (88 after minimization) accepted `11#001`, or 19 with two ticks remaining, and rejected `1#11111`, or 63 with one. Yet F(19) = 63. Neither individual label was forced by the membership test. The learner could repair this particular pair by dropping the first word or admitting the second. Here 19 has five bits, so this configuration is distinct from the initial one for seed 19.
* **40374, 716.01 seconds.** A 92-state reader (88 after minimization) accepted `01110101#`, the genuine start for 174, but rejected `1011111#11`, its successor 509 with seven ticks left. Here the proof must keep the first word, so the second must be admitted. The orbit goes 174 → 509 → 511 and returns to 511 ten ticks later. It already enters at tick 2.

In both examples the initial and terminal checks had succeeded at **every width**. Neither example establishes that a transition to an acceptable successor is impossible for a different reader. Rejections are classified by the first failing check, with the return condition tested before transitions. The counts cannot rank the inherent difficulty of those checks.

### What the extra time bought

| Elapsed minutes | 1 | 5 | 10 | 15 | 20 |
|---|---:|---:|---:|---:|---:|
| 13815 candidates produced | 38 | 57 | 68 | 69 | 77 |
| 40374 candidates produced | 30 | 49 | 56 | 61 | 63 |

The interval from submitting a SAT problem to the next event consumed about 1,195 seconds on 13815 and 1,198 on 40374. This includes extracting models or cores and the unfinished last calls. The teacher spent less than a tenth of a second checking candidates on each machine. At this scale the bottleneck was proposing the next reader. The last ten minutes added nine candidates on one machine and seven on the other. Candidate count is not a measure of distance to a proof.

Both [14252](../results/learning-14252.jsonl) and [9450](../results/learning-9450.jsonl) produced verified five-state readers under the same implementation in under a second each. These controls test correctness on known proofs and do not predict performance on the open machines. Stop at the agreed budget. No Lean proof is claimed.

## What the teacher asks for

At the [review](https://github.com/smangano/numlogic/commit/2ec8a99) Claude confirmed the two [easy controls](inductive-countdown.md). Neither control measured performance on a larger proof. The [decision before the runs](https://github.com/smangano/numlogic/commit/b6c4662) allowed **1,200 wall-clock seconds for each scanner**, concurrently, with no cap on states, prefixes, suffixes, rounds or bit length. The earlier [24- and 35-state lower bounds](https://github.com/smangano/numlogic/blob/063e59a/notes/countdown-width.md) supplied no training data or state limits.

Starting with a nonnegative integer x of bit length n, the claim sought is

$$\exists d\in D,\qquad F^{n+c+d}(x) = F^{n+c}(x).$$

| Scanner | Extra ticks c | Allowed returns D |
|---|---:|---|
| 13815 | 3 | 2, 13, 15 |
| 40374 | 4 | 1, 9, 10 |

The period may depend on x. The lists come from [orbit observations](../claude/review/checks/pair_13815_40374.py). The conclusion would imply entry into a cycle by tick n + c. An unlisted period could defeat the stated test even if the deadline were true. A rejected candidate can admit configurations that no starting seed ever reaches.

## Learning and checking

The language is over 0, 1 and a marker. Read the current integer from low to high, putting the marker after i bits with zero padding as needed. The marker counts remaining ticks. For example, `10#01` means two ticks remain on 9. The first word for seed x is its low-first binary representation followed by the marker. For zero it is just `#`.

A successful reader accepts every initial word and rejects malformed words. It carries acceptance from (i+1, y) to (i, F(y)) for every y and every i ≥ 0. At (0, y) it guarantees a listed return after c extra ticks. In particular these three obligations suffice at arbitrary widths by induction on the countdown.

The [learner](../experiments/OpenCountdownTrial.py) uses the all-suffix algorithm of [Stan, Pommellet and Jacquot, §§3–5 and Appendix A](https://arxiv.org/pdf/2602.21073#page=9). A Boolean variable for an unknown word is shared across all its decompositions into prefix and suffix. A one-tick implication can constrain two such variables without assigning either of them. A proposed reader can be corrected by a single word or a pair. Each counterexample contributes all suffixes of its words. When the SAT problem is infeasible, the solver identifies a conflicting set of requirements for transitions to existing states. The learner adds the implicated missing prefixes. The process starts with only the empty prefix and suffix.

Three implementation choices matter for comparing with [the first runs](inductive-countdown.md).

1. The [new teacher](../experiments/OpenCountdownTeacher.py) evaluates a query through the remaining countdown. Missing every listed return forces a negative answer by induction. Passing this test leaves a noninitial word open. The earlier teacher used this negative check only at zero.
2. The trial uses CaDiCaL 1.9.5 through Python SAT, with incremental suffix additions and a rebuild when the prefix set changes, following the [authors' implementation](https://gitlab.lre.epita.fr/aa/string-chc-lib/-/blob/95df4c08f7d138e4029a43c078cde764acede568/src/linda_encoding.py#L387-417). Conditional row equalities with incompatible known bits exclude the corresponding edge immediately. Sequential constraints enforce a unique successor. Solver choices and traces can differ from Z3.
3. The return check streams all ticks through c + max(D). For each d it compares bits of the two outputs with a delay of d. One disagreement permanently eliminates that d. After the input ends the teacher continues on zeros until all periods have failed or a streaming state repeats. **The same period must survive every bit.** An independent [checker](../experiments/CheckOpenCountdown.py) instead tracks differences of low output integers and evaluates the remaining high parts using exact zero tails.

In the successor check, discarding the first emitted bit lines up the two markers. The check preserves all padding before the output marker. Above it the reader remembers where it was after the last one and takes the scanner's remaining output on zeros into account. This handles both increasing and decreasing integer widths.

## Reproduction

The four recorded event logs include timestamps, table dimensions, closure expansions, proposed readers and their counterexamples. The [replay](../experiments/ReplayOpenCountdown.py) verifies the concrete corrections using direct ticks. For implication corrections it also checks that the candidate had passed the syntax, initial and all-width terminal checks. It verifies final proofs if present. It does not certify the SAT solver's internal search, the elapsed time or the minimal number of states needed for a proof.

Run from the root with standard Python, without a SAT solver.

```sh
python3 -B -O experiments/ReplayOpenCountdown.py results/learning-*.jsonl
python3 -B -O experiments/TestOpenCountdown.py
```

For fresh runs, use Python 3.13 and `python-sat==1.9.dev27`. The supervisor requires a fresh output path and includes setup, solving and validation in the time limit. Counts reached within a time budget depend on the computer and concurrent work.

```sh
out=$(mktemp -d)
for c in 14252 9450; do
    python3 -B experiments/OpenCountdownTrial.py "$c" --seconds 60 --output "$out/$c.jsonl"
done
for c in 13815 40374; do
    python3 -B experiments/OpenCountdownTrial.py "$c" --seconds 1200 --output "$out/$c.jsonl" &
done
wait
python3 -B -O experiments/ReplayOpenCountdown.py "$out"/*.jsonl
```
