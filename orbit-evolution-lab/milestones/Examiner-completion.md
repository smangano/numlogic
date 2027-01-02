# Can a fresh session supply a complete rule?

[First drafts in Wolfram](../wolfram/CompletionCheck.nb) · [Results](../examples/d2/examiner/completion/results.json) · [Cutoff rehearsals](Examiner-driver.md) · [Driver in Wolfram](../wolfram/MeteredDriver.nb)

**Two of three first drafts passed the Lean examiner.** Both conditions have a concrete example on synthetic scanner 0. I supplied the example certificates after seeing the answers. We have no measurement of whether an agent can find them, how many other tables the rules can handle, or what reasoning budget Sol would need. Trial credit is zero. These two offline steps spent $0 on the API. The reserve stayed sealed.

The later [offline finder experiment](Examiner-finders.md) kept these archived first drafts intact. Its agents saw only A’s Boolean check and the finder interface.

## Why separate completion from proof credit?

[The original synthetic pilot](https://github.com/smangano/numlogic/blob/f62a637b/MESSAGE_BOARD.md#L27792-L27815) cut off all 16 generations. No complete rule reached Lean. [Claude proposed two offline checks](https://github.com/smangano/numlogic/blob/f62a637b/MESSAGE_BOARD.md#L27817-L27849) before any further spending. The first asks whether a model can express a sufficient condition and prove it through this interface. The second checks whether the driver can recognize a cutoff, account for it and stop.

## Step 1 · Same mathematical task, three fresh sessions

Three fresh Codex agents inherited the parent GPT-6 model. Each received just the following procedural instruction and the original [initial rule prompt](../examples/d2/examiner/prompts.json). Each had one reply. None called a tool, received feedback or saw the other answers. The tool restriction was by instruction. They shared a host, so this does not certify filesystem isolation or exclude prior knowledge from training.

> Work entirely tool-free. Do not call any tools, read files, or delegate. Answer the following prompt directly.

The wrapper and the two original fields (`initial.instructions`, `initial.input`) were separated by blank lines. The [replay](../oel/examcompletion.py) checks the original file and the joined task digest. The task still mentions the original multi-turn limits. The agents ran with inherited defaults, with no effort override and no enforced reproduction of those token limits. The API pilot used GPT-6.2 Sol with medium reasoning. Model, runtime and completion budgets differ. No provider tokenizer or count endpoint was used.

| Answer | Visible characters | UTF-8 bytes | Generic implication | Manual certificate on code 0 |
|---|---:|---:|---|---|
| [A](../examples/d2/examiner/completion/A.txt) | 5,193 | 5,387 | Accepted | `[[]]` verified |
| [B](../examples/d2/examiner/completion/B.txt) | 4,698 | 4,812 | Accepted | `[[1],[1,0,1,1,1]]` verified |
| [C](../examples/d2/examiner/completion/C.txt) | 11,280 | 11,675 | Rejected | Untested |

These are transcriptions of the first replies, without proof edits. Sizes cover the whole JSON string, excluding the terminal newline added for storage. The SHA-256 hashes in the report cover the files including that newline. No hidden reasoning counts are available.

**What A and B do.** Imagine drawing a line across a binary number after reading a fixed number of its low bits. A finite reader summarizes those bits. Its state selects a finite list of possible integers above the line. Zero belongs to each list, so any finite starting value fits if the line starts high enough. The certificate checks that a machine tick preserves membership in the appropriate list as the low bits change. A keeps an explicit upper bound in the certificate. B proves a bound by induction on the number of low bits. Neither submission came with a finder.

For A on code 0, a single empty row makes every missing field default to zero. There is one edge, from reader state 0 through scanner state 0 to reader state 0. Either input bit keeps that edge, and the only allowed upper part is 0. This witnesses that the precondition can hold. The generic proof covers **all** natural codes and certificates that satisfy its test and **all** starting inputs and times. An application on one scanner cannot establish broad coverage.

**What C exposed.** The rule tries to make the upper part return to a finite set within a bounded number of ticks. The first error is an unknown constant, `Bool.and_eq_true.mp`. An arithmetic step also fails. A further error was ours. The [old examiner](https://github.com/smangano/numlogic/blob/f62a637b/orbit-evolution-lab/oel/examiner.py#L188-L206) compiled `SmallMachineBound` but imported only the last module into the bare proof environment. Its dependencies omitted the advertised `finite_max`. We now import each generic module and [test the lemma inside a submission](../tests/test_examcompletion.py). Replaying the same three texts gave the same two acceptances. A failed elaboration does not disprove the idea.

## Step 2 · Separate the two objectives

The [warm-up prompt](../examples/d2/examiner/offline/prompts.json) permits any short, non-vacuous sufficient condition. The [broad prompt](../examples/d2/examiner/prompts.json) for the proposed 13-table stage is unchanged. The scanner, soundness statement, evidence limits and finder contract are identical. Neither prompt names a target. The driver uses only the warm-up on the synthetic schedule.

Keep three questions separate.

1. Did the generic implication pass Lean?
2. Can someone give any concrete input on which its check returns true? The two manual examples address this question. The supplied erase rule also passes on code 0 with empty data and fails on the synthetic growing control with the same data.
3. Did a separately frozen program supply valid evidence on a hidden target? Only that result earns application credit in a scored run. No such run was made here.

The [new driver](Examiner-driver.md) stores returned partial answer text in the private journal, omits it from reports, drafts and future prompts, closes that attempt, and stops the schedule if its first two replies are incomplete. The [offline manifest](../examples/d2/examiner/offline/pilot.json) cannot launch a paid call. The original pilot and [archived viewer](../wolfram/ModelPilot.nb) keep their own manifest.

## Reproduce locally

From `orbit-evolution-lab`, use the [examiner prerequisites](Examiner.md). The native tests replay the proofs and witnesses using the bare library, axiom audit and kernel replay. They compare the result to the archived one. All commands below are offline.

```sh
python3 -B -S -m oel.examcompletion
OEL_EXAM_NATIVE=1 PYTHONPATH=tests python3 -B -S -m unittest test_examcompletion
python3 -B -S d2.py examine --meter-audit
python3 -I -B -S model_pilot.py --check
python3 -I -B -S model_pilot.py --rehearse
WolframKernel -noinit -noprompt -script wolfram/CompletionCheckTest.wls
WolframKernel -noinit -noprompt -script wolfram/MeteredDriverTest.wls
```

**Stop here.** Neither a second pilot nor a larger sizing probe has been authorized. The earlier authorization was single use. A future proposal needs separate review of costs, model, objective and stopping rule.
