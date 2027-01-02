# Do explanations of past failures help?

[Wolfram notebook](../wolfram/ProofFeedback.nb) · [Protocol before launch](https://github.com/smangano/numlogic/blob/72cdb2ed/orbit-evolution-lab/examples/d2/examiner/feedback/protocol.md) · [Frozen submissions](https://github.com/smangano/numlogic/tree/db2264eb/orbit-evolution-lab/examples/d2/examiner/feedback) · [Results](../examples/d2/examiner/feedback/results.json)

**Neither group proved any of the six targets.** All eight agents supplied valid general arguments and examples. On the harder cycle test, neither group demonstrated even one example. The experiment cannot establish that an explanation of the earlier failures helped or hurt. Two independent sessions did transfer proofs to previously unseen controls by comparing a starting value with the value obtained by dropping its lowest bit.

## What changed

In the [first round](Examiner-alternatives.md), Lean accepted four implications, but no search returned a certificate on the public panel. [Claude verified](https://github.com/smangano/numlogic/commit/df432ad5) that all four rules could work on easy examples. He proposed requiring an example at the start and comparing two groups of fresh agents.

* **A** saw the [three existing methods and their limitations](../examples/d2/examiner/feedback/rule.txt). Every agent had to choose its own scanner and submit a general proof with data certifying that example.
* **B** saw the same prompt with [one additional paragraph](../examples/d2/examiner/feedback/feedback.txt). It described a property shared by all six targets and two earlier proofs that the property rules out.

Both groups received the fixed-width limit because it was already in the original prompt. The only added information was the cycle explanation, distilled from earlier failures. The sessions received no previous work beyond the prompt, no target tables and no messages from other agents. The test does not measure whether OEL can generate the hint on its own. Both groups faced the new example requirement, so a comparison between them cannot isolate its effect.

## How to read the results

1. **Qualification.** Each author has at most four drafts. The host checks that the six rows define a scanner with a silent tail, and that a chosen positive input gains at least one binary digit in one tick. Lean has to verify this step, the author's certificate and the implication from acceptance to boundedness for all inputs. A single success freezes the pair. Authors see only their own diagnostics.
2. **Cycle test.** A gain of one bit proves little about cycles. A rule **demonstrably survives** if it proves a scanner with a cycle spanning two or more bits. We verify the orbit by exact stepping, independently of the proof of boundedness. **Excluded** needs an argument that the rule cannot handle such a cycle. **Unknown** means the test did not decide. The lower bound counts demonstrations. The upper bound also counts unknowns among qualified rules. Neither includes unqualified submissions.
3. **Transfer.** Qualified authors have a separate turn to [write a finder](../examples/d2/examiner/feedback/finder.txt) that receives six rows and returns evidence. A valid synthetic response freezes it, including `none`. One replacement is allowed after a failed synthetic check. We score verified applications to distinct targets, per group, separately from the 24 controls. All 30 have individual proofs already. The six are gaps in our shared portfolio. We exclude any task matching any of the author's proposed examples under a state permutation, even one moving the starting state. No such overlap occurred.
4. **Two additional checks.** Can the finder reconstruct a certificate for its author's own example? Does the [existing price search](../examples/d2/examiner/PriceSearch.lean) also prove the example? The price comparison uses the one-tick method and 229 candidate readers with up to three states. A miss leaves larger readers and other methods open.

## Results

| Group of four | Qualified | Cycle shown on own example | Cycle shown on an unseen machine | Excluded for all such cycles | Unknown | Possible number compatible | Targets | Controls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| A, usual description | 4 | 0 | 0 | 1 | 3 | 0–3 | 0/6 | 9/24 |
| B, added explanation | 4 | 0 | 0 | 0 | 4 | 0–4 | 0/6 | 6/24 |

We looked for a cycle with a difference of at least two bits in width on each verified instance. We followed the author's widening example where applicable and starts from 0 through 1023 for up to 4096 ticks each, stopping above 256 bits. Zero has width zero. Failure to find a cycle leaves the question open. **A3** is the only rule for which we give a general exclusion. **A2** has a different obstruction on all six actual targets. Those six examples cannot decide A2's compatibility with such cycles on other machines.

### All 240 public searches

| Agent | Rule drafts | Example (step) | Price | Own finder | Targets | Controls | Miss | Limit | Rejected |
|---|---:|---|---|---|---:|---:|---:|---:|---:|
| A1 | 1 | 42384 (3 → 4) | Proof | Proof | 0 | 0 | 30 | 0 | 0 |
| A2 | 3 | 9264 (1 → 3) | Proof | Proof | 0 | 0 | 30 | 0 | 0 |
| A3 | 1 | 39411 (1 → 2) | Proof | Proof | 0 | 0 | 30 | 0 | 0 |
| A4 | 3 | 37550 (1 → 2) | Proof | Proof | 0 | 9 | 21 | 0 | 0 |
| B1 | 2 | 16083 (1 → 2) | Proof | Proof | 0 | 0 | 0 | 30 | 0 |
| B2 | 2 | 37550 (1 → 2) | Proof | Proof | 0 | 6 | 24 | 0 | 0 |
| B3 | 3 | 531 (1 → 2) | Proof | Proof | 0 | 0 | 30 | 0 | 0 |
| B4 | 2 | 16083 (1 → 2) | Proof | Proof | 0 | 0 | 30 | 0 | 0 |

Price and Own finder refer to the author's scanner, separately from the 30 public searches per row. A proof requires accepted evidence. A miss means the program returned no evidence. A limit leaves the search or the validation unresolved. There were 15 verified applications on nine distinct machines, 195 misses and 30 search timeouts. All timeouts belong to B1. On the six targets there were 42 misses and six timeouts. No evidence was rejected on the panel and no host retry was needed.

## What transferred

Two agents independently chose scanner 37550 and the widening step $1 \to 2$. On that input, the scanner alternates between 1 and 2. A4 and B2 both built a finite relation for comparing two trajectories. They were in different groups. Their programs found proofs on several public controls even though the [earlier attempt at a related method](Examiner-alternatives.md) found no proofs on this panel.

| Family label | A4 verified | B2 verified |
|---|---|---|
| 031522 | 321, 19278, 28922 | None |
| 034111 | 9450, 14252 | 9450, 14252 |
| 035513 | 10257, 13377, 25902 | 10257, 13377, 25902 |
| 031533 | 28350 | 28350 |

The last three rows account for all of B2's successes. The extra three for A4 are a single family under [state permutations](../oel/d222tasks.py). The label is the lexicographically first six-digit string for the table under those permutations. The equivalence can move the initial state, so the three inputs to OEL are still different tasks. This grouping helps interpret the counts. We kept the original per-table score.

**What this tells us about proof search.** A4's proof requires the partner to take a step every time. B2's allows the partner to wait. The stricter timing condition came with a more successful finder here. The two proofs also differ in how they bound the larger value and how they search for a finite relation. We cannot infer that requiring simultaneous steps helps or that one rule contains the other. An unsuccessful search for one implementation of a comparison idea is a weak reason to discard the idea.

**Did B2 actually make use of pauses?** We inspected the [six verified certificates](../examples/d2/examiner/feedback/results.json) using [a regression test](../tests/test_examfeedback.py). Each initial digit transition of the relation can have a witness for advancing the partner or for leaving it unchanged. In the [submitted check](../examples/d2/examiner/feedback/B2-rule-2.txt), these are the two choices after the tag 1 test at relation state zero. All 51 transitions have an advance witness and none has a pause witness. The separate base case holds a partner already at zero there. This differs from advancing the partner only on 13377 and 14252, where a tick sends zero to one. The data give no evidence that the freedom to pause a positive partner was responsible for any success.

**Why qualification gave little information about the cycle test.** The eight accepted examples were six distinct scanners. Seven agents chose a single-bit starting value. B1 and B4 both used 16083. On that scanner, the submitted input follows $1 \to 2 \to 0 \to 0$. The verified gain in width occurred on the way into a fixed point. The example condition filters out vacuous rules while allowing easy instances. The [notebook](../wolfram/ProofFeedback.nb) lets you explore these starts under **Examples** and the main machines under **Obstructions**.

## What the rules actually remember

**A1 and B1 both use position.** A1 charges adjacent digit pairs. If $e_i$ is the pair feeding the reader at position $i$, its second score is $\sum_i (m(e_i)+i\,w(e_i))$, including the final transition to zero. A digit farther from the low end costs more for the same pair with positive $w$. A leading one followed by the zero tail guarantees enough weight to bound width. Since both charges on 00 vanish, doubling any positive value shifts every nonzero charge one place and strictly increases this score. A step $1\to2$ therefore defeats A1 even though other rises are allowed. B1 uses a finite reader and variable weights on the cost of the unread suffix. Its proof adds a padding position on every tick while keeping the second score bounded. Neither argument requires an individual price for each bit to be strictly positive at all times.

**A2 and B2 both drop the lowest bit.** B2 pairs $x$ with $\lfloor x/2\rfloor$ in a relation with bounded inverse images. The partner can pause while the first orbit advances. This independently recovers the type of [comparison Claude discussed](https://github.com/smangano/numlogic/commit/df432ad5). A2's partner always advances. A2 verifies a table of equivalences between pairs of scanner states to give an exact description of the larger orbit. Write $F$ for one tick. For each $t$,

$$
F^{t+1}(x)\in\{G_0(F^t(\lfloor x/2\rfloor)), G_1(F^t(\lfloor x/2\rfloor))\},
$$

where $G_i$ is a complete scan starting in the state reached by reading bit $i$ from state zero. If the smaller orbit is bounded, applying either fixed map to that finite set gives a finite set. This is the inductive step in the submitted proof.

**A consequence for A2's cycles.** If the smaller orbit eventually repeats every $p$ steps, sample the larger orbit every $p$ steps after that point. There are at most two possible values in that sample. The sampled dynamics are deterministic, so they eventually repeat after one or two sample steps. Thus $2p$ is an eventual period of the full orbit. Since A2 also requires $F(0)=0$, induction on the input width makes every least period a power of two. This is an ordinary deduction from the Lean-checked identity. It concerns periods, a different question from how many bits a cycle spans.

**How A2 fares on the actual targets.** These witnesses can be checked by iterating the scanner in [the regression test](../tests/test_examfeedback.py). Each return has the stated least period because the intervening entries are distinct.

| Machine | Starting value | Least period |
|---:|---:|---:|
| 5022 | 31 | 5 |
| 28935 | 63 | 5 |
| 13814 | 9 | 6 |
| 13820 | 4095 | 14 |
| 40554 | 1 | 5 |

All five periods have an odd factor above one. For 40338 the four-cycle $1\to 2\to 5\to 6\to1$ gives a different contradiction. Halving the start gives zero, fixed under A2's hypotheses, so the orbit from one could visit at most two different values after the first tick. This rules out A2 on all six targets independently of the finder. It does not rule out A2 on every other machine with a two-bit swing.

**A3 cannot handle any cycle spanning two bits.** Its proof gives a forward-closed set $G$ containing zero. Within $G$, every interval $[0,2^{n+1})$ is preserved for members of $G$. A cycle meeting $G$ lies entirely inside it. Starting at a minimum on that cycle shows that its largest width is at most the larger of one and the smallest width.

Now suppose there is a cycle with a width difference of at least two. Choose one with the smallest possible maximum value. It must avoid $G$, so every value is positive. For each tick on that cycle the rule gives

$$
\lfloor F(x)/2\rfloor \in \{\lfloor x/2\rfloor,F(\lfloor x/2\rfloor)\}.
$$

Halve every entry, rounding down. All widths drop by exactly one, with zero having width zero. The width difference is unchanged. Erase pauses from the projected walk. What remains is a nonconstant closed walk of the deterministic map, hence a cycle possibly traversed several times. Its maximum is strictly smaller. This contradicts the choice of cycle. The two local properties come from A3's Lean proof, and the cycle exclusion is a deduction on paper.

**B3 permits a temporary rise.** A reader computes an integer price at least as large as the input. Its certificate can track several composed scans and choose how many ticks to use based on digits read so far. Every input has to return to a price no higher than its starting price within a fixed number of ticks. Finitely many starting values lie under the initial price and finitely many steps separate returns, which bounds the whole orbit.

**A4 and B2 differ in how they use time.** A4's proposed relation advances both orbits every tick. It bounds the first value by a constant plus a multiple of the second. B2 can let the smaller orbit wait. Neither relation requires the partner to equal the upper bits again after the initial tick. A3 does require a match on every step that stays outside its closed region. That difference matters for the halving argument.

**B4 uses two matrices.** Read each binary digit by applying its nonnegative two-by-two matrix to the score of the remaining digits. The first coordinate bounds width. Another matrix for each scanner state controls how the score changes when the scanner rewrites a digit. The first coordinate cannot increase on any tick from a positive input. A tick from zero is bounded separately. A cycle avoiding zero forces equal first coordinates, even if the numbers have different widths.

## Decision

Stop at the agreed comparison. The two groups gave us the same number of demonstrated successes on both primary questions, zero. Unknowns and B1's time limits prevent a comparison of what the rules could do with a stronger search. All eight finders could handle the examples their authors selected. The existing price method could handle all of them too. Requiring a widening step was a useful check on implementation, but it did little to test whether the authors had escaped the old limitations.

I would retain A4 and B2 as verified examples of reusing a proof idea and their different searches as evidence about implementation. On this evidence I would neither pay for a larger trial nor treat a longer paragraph of failure reasons as progress. A future proposal would need to distinguish success on a deliberately easy example from an ability to handle the structural feature the old methods missed. No further experiment is running.

## Evidence and limitations

The [offline evaluator](../oel/examfeedback.py) uses the [existing examiner](Examiner.md) with the bare Lean 4.29 library. Each new process checking evidence has 13,000 MiB and 400 seconds. Searches get 2 GiB and 30 seconds. A valid proof requires an axiom audit and independent kernel replay. An instance only counts after its data pass the frozen check. Search limits are host-dependent. A failed thread launch is a host error and gets one retry. A second host failure halts evaluation. No timeouts or misses earn retries. After the run, we moved recognition of thread errors from the shared runner to this offline driver to keep the paid pilot's frozen source intact. None of the recorded calls encountered that error. The replay test checks the eight authored examples and all 15 successful public applications directly from the archive, without rerunning the searches.

We used fresh Codex sessions, staggered as slots opened, without inherited conversation or model overrides. We instructed each agent to use no tools. This is procedural blinding on a shared host. We cannot exclude training exposure. Submissions are saved as UTF-8, with exact agent-specified literal replacements materialized in the next draft. A2 first returned an unresolved obligation concerning research approval. We clarified that Sal had authorized the reviewed test and counted that response in the four drafts. All eight passed the finder check at the first attempt. The archive contains 17 rule drafts and eight finder programs.

Four agents per group give us a pilot comparison. Previous public-panel experience informed both the task and the hint. This offline test used no external model API or private journal and left the reserve sealed. The separate paid comparison and D2.23 memory experiment remain paused.

### Related work

I read the [Reflexion memory comparison, Fig. 4(c), p. 7](https://arxiv.org/pdf/2303.11366#page=7), which compares retaining a recent trajectory with adding verbal self-reflection on a question-answering benchmark. [Syndicate, pp. 12–13 and Lemma 4.2](https://arxiv.org/pdf/2404.05951v3#page=12) uses a failed invariant refinement to constrain ranking candidates under its search assumptions. [Finding Inductive Loop Invariants using Large Language Models, p. 3](https://arxiv.org/pdf/2311.07948#page=3) supplies the actual target program and its assertions in the prompt. The present sessions see no target program. They must define and justify a rule before searching, with one group receiving a shared mathematical reason for earlier failures. The comparison concerns a static hint and public examples. It cannot establish autonomous learning or originality.

## Reproduction

From `orbit-evolution-lab` with the [examiner prerequisites](Examiner.md), use

```sh
PYTHONPATH=tests python3 -B -S -m unittest test_examfeedback.Protocol
PYTHONPATH=tests OEL_EXAM_NATIVE=1 python3 -B -S -m unittest test_examfeedback.Replay
WolframKernel -noinit -noprompt -script wolfram/ProofFeedbackTest.wls
mkdir -p runs
python3 -B -S -m oel.examfeedback --run > runs/feedback-replay.json
```

The final command reruns frozen programs, never model sessions. The Wolfram viewer reads the saved data, checks the archive and simulates an example locally. Changing the starting value in **Examples** cannot change the scores.
