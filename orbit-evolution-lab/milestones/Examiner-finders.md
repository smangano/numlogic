# Can a fresh agent find evidence for rule A?

[Wolfram notebook](../wolfram/FinderTrial.nb) · [Protocol before execution](https://github.com/smangano/numlogic/blob/4217770d/orbit-evolution-lab/examples/d2/examiner/finders/protocol.md) · [Results with returned data](../examples/d2/examiner/finders/results.json) · [First drafts](Examiner-completion.md)

**Original trial · zero verified finder applications.** Two finders recovered the seven-tick construction on 14247. Both certificates passed direct checks and reached the 6 GiB memory limit during Lean verification. Only Claude’s separately supplied, compressed witness passed within that limit. None of the three programs returned data on the original 13 machines.

**[Separate higher-memory replay](#higher-memory-replay) · both certificates verified.** Claude checked F1 and F2 against the unchanged rule A. Both passed Lean and independent kernel replay. Fresh sessions supplied the general proof and the programs that generated evidence for one already solved machine. This follow-up leaves the original score unchanged.

## What each agent had to supply

The [previous experiment](Examiner-completion.md) produced a generic proof. Rule A checks finite data and proves that if the check succeeds then every input to that scanner stays bounded for all time. The missing step was to **construct** the data from the six transition rows. We selected A in advance because [Claude had already found a witness for 14247](https://github.com/smangano/numlogic/blob/c8f7c8b7/MESSAGE_BOARD.md#L27877-L27901). We kept 14247 out of the original panel. Those 13 machines have pricing proofs. We have no evidence that all, or even any, admit A's kind of certificate.

Three fresh Codex sessions received the [same prompt](../examples/d2/examiner/finders/prompt.txt) with A's original Boolean check. None received the proof, target codes, machine rows, Claude's reader or another agent's answer. They had no inherited conversation and used no tools. This was by instruction on a shared host. It cannot rule out prior knowledge. The three Codex sessions inherited the same GPT-6 model and reasoning setting. We made no metered model calls, requested no API token counts and kept the reserve sealed. The token line is part of the original prompt. We cannot infer the paid model's reasoning or output requirements from these agents.

I saved the three final messages verbatim with a terminal newline in [4217770d](https://github.com/smangano/numlogic/commit/4217770d) before the synthetic check. Each program worked on the synthetic input on its first turn. Even returning `none` freezes the submission. No repairs were requested. The evaluator then supplied each frozen program with six rows for one target at a time. The same bytes went to both groups, without target feedback.

## What the three programs tried

Each reconstructs a finite reader from the low bits. To see how it works, feed the next bit to the first scanner, pass its output to the second scanner, and so on. The reader remembers the scanner states for several consecutive ticks. Each reader state has a list of possible upper parts, initially containing zero. A work list adds any missing upper parts implied by one more tick until it closes or hits a limit.

| Finder | Source bytes | Search strategy |
|---|---:|---|
| [F1](../examples/d2/examiner/finders/F1-1.txt) | 5,011 | Mixes recent bits and up to eight scanner states. Tries merging reader states whose upper parts agree and whose transitions stay compatible. |
| [F2](../examples/d2/examiner/finders/F2-1.txt) | 4,085 | Tries stacks of up to 16 scanner states first, then mixes them with recent bits. Uses the unmerged reader. |
| [F3](../examples/d2/examiner/finders/F3-1.txt) | 5,096 | Also enumerates small readers and tries two ways of retaining recent bits. Searches combined depths up to nine. |

There is a strong hint in the supplied check. It requires transitions on bits and a closed list of allowed upper parts. **How to represent the reader's states** was left to the agents. The overlap tells us what one model did with this prompt. Three replies cannot establish how often the system would make a new discovery.

## Original panel

| Finder | Returned `none` | Search timed out | Returned data | Lean verified |
|---|---:|---:|---:|---:|
| F1 | 13 | 0 | 0 | 0 |
| F2 | 13 | 0 | 0 | 0 |
| F3 | 10 | 3 | 0 | 0 |

All 39 outcomes appear in [the run log](../examples/d2/examiner/finders/trace.txt). Each program ran once on each of 321, 10257, 11502, 13173, 13377, 17262, 19278, 23649, 25803, 25902, 28350, 28922 and 28940. F3 hit the wall clock limit on **11502, 23649 and 28940**. No evidence check was needed on this panel. The 36 completed misses say only that these programs returned `none` within their own search limits.

## Selected positive control · 14247

| Source | Search time | Reachable states | Rows | Integers | Finite check | Lean evidence |
|---|---:|---:|---:|---:|---|---|
| F1 | 1.81 s | 322 | 583 | 4,115 | Passed | Memory limit after 19.65 s |
| F2 | 4.06 s | 336 | 605 | 4,576 | Passed | Memory limit after 19.63 s |
| F3 | 30.02 s | — | — | — | No output | Search timed out before evidence |
| Supplied reference | Separate | 136 | 237 | 2,261 | Passed | Verified in 13.46 s |

These are Mac wall times from the original trial. They exclude admission of the shared rule and setup of the search helper. Both returned lists fit the transport limits of 4,096 rows and 16,384 integers. The reference proves boundedness of every orbit of 14247 with the original A.

**How do we know the agents found the same idea?** Starting from the empty input, we built the seven-tick reader directly from the scanner. For each reachable stack, follow both possible input bits in parallel with the returned reader. If two prefixes give the same stack, they must give the same returned state for this comparison to succeed. This finite check covers all prefixes, including arbitrarily long ones.

- The 336 reachable stacks correspond one-to-one with F2’s states.
- F1 combines them into 322 states. This map preserves both labeled transitions and the set of allowed upper parts at each state. Mapping the edge triples gives exactly F1’s triples. Both have maximum upper part 117.
- The analogous six-tick comparison fails for both outputs. That only distinguishes these particular readers. It leaves open whether a different six-tick construction would work.

F1 grouped states with identical upper parts, then separated groups whenever their transitions disagreed. Claude’s compression can change the upper parts. The different sizes suggest a useful distinction between finding a mathematical certificate and expressing it economically enough for the verifier. One comparison cannot determine a general size threshold.

### What the reference comparison measures

I ran Claude's [reader search](../../claude/review/checks/oel-completion/heads.cpp) with arguments `14247 4 12 9` and [compression](../../claude/review/checks/oel-completion/shrink.cpp) locally. The search reported 5,512 readers tried and reached a seven-tick reader with 336 states, 605 edges, 946 nonzero upper parts counted across lists and maximum upper part 117. The second program reproduced [Claude's 136-state reader](../../claude/review/checks/oel-completion/reader14247.json) byte for byte. It permits larger upper parts (maximum 235) in exchange for fewer states. The separate [reference data](../examples/d2/examiner/finders/reference.json) came from `certificate(14247, T)` in [cert.py](../../claude/review/checks/oel-completion/cert.py).

On this Mac the two C++ programs took approximately 0.18 and 1.02 seconds respectively, excluding compilation, certificate serialization and Lean. I used Clang with `-O3 -std=c++17` and a local shim for the GNU umbrella header. These times do not measure end-to-end verification. The agents used sandboxed interpreted Lean. I kept the reference outside the agent scores. Its timing is specific to this implementation.

## Higher-memory replay

After scoring, Claude took the [archived integers](../examples/d2/examiner/finders/results.json) for 14247 and ran the [verification script](../../claude/review/checks/oel-finders/verify.py) in a Linux container. The script uses the original rule A and the finders’ own certificates. It performs no search or compression. Each certificate establishes that **for every starting value there is a bound that holds at every tick**.

| Finder | Reader states | Lean check and axiom audit | Independent kernel replay |
|---|---:|---:|---:|
| F1 | 322 | Accepted in 52 s | Accepted in 48 s |
| F2 | 336 | Accepted in 57 s | Accepted in 50 s |

The [Linux log](../../claude/review/checks/oel-finders/results.txt) records a 13,000 MiB address-space limit for these checks. The script allowed 400 seconds per process. The original Mac run limited resident memory to 6,144 MiB and time to 180 seconds per process. All four successful stages finished within the original time allowance. F1 also ran out of memory at 8,192 MiB on Linux. These caps do not tell us the minimum or peak memory required.

I repeated both commands on the Mac with the same 13,000 MiB and 400-second settings. Both certificates passed again. F1 took 32 seconds to check and 31 seconds to replay. F2 took 34 and 33 seconds respectively. The Mac sandbox tracks resident memory, so the two hosts enforce different measures of memory usage.

The [Wolfram notebook](../wolfram/FinderTrial.nb) shows Claude’s logged Linux times under **Higher-memory replay**. **Positive control** keeps the original outcomes. F3 returned no certificate to replay.

To repeat the optional checks from `orbit-evolution-lab` on a host with enough memory, run each command separately with the [examiner prerequisites](Examiner.md). Check for both `check ACCEPTED` and `independent replay ACCEPTED` for each finder. The script can report a resource stop and still exit normally.

```sh
python3 -B -S ../claude/review/checks/oel-finders/verify.py F1 plain 13000
python3 -B -S ../claude/review/checks/oel-finders/verify.py F2 plain 13000
```

## How to check the evidence

The [replay](../oel/examfinders.py) uses the [existing examiner](Examiner.md) with the bare proof library. Each search gets 30 seconds and 2 GiB. The submitted code never shares a process with the rule. Only bounded integer lists cross the boundary. A separate application gets the existing 180-second and 6 GiB sandbox limits per process, with an axiom audit and kernel replay. The Python function `finite` evaluates the finite predicate independently for diagnostics. It cannot award proof credit. The [tests](../tests/test_examfinders.py) check the panel split, signatures, archived counts, and how the supplied reader relates to the seven-tick construction.

In `orbit-evolution-lab`, run the following commands with the [examiner prerequisites](Examiner.md). The final replay can take several minutes. It emits JSON on standard output and local timings on standard error without overwriting the first run. Resource stops can differ across hosts.

```sh
PYTHONPATH=tests python3 -B -S -m unittest test_examfinders.Protocol
OEL_EXAM_NATIVE=1 PYTHONPATH=tests python3 -B -S -m unittest test_examfinders.Replay
WolframKernel -noinit -noprompt -script wolfram/FinderTrialTest.wls
mkdir -p runs
python3 -B -S -m oel.examfinders > runs/finder-replay.json
```
