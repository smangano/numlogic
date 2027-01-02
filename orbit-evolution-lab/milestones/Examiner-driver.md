# Rehearsing the metered model trial

[Wolfram notebook](../wolfram/MeteredDriver.nb) · [Warm-up prompts](../examples/d2/examiner/offline/prompts.json) · [Broad prompts](../examples/d2/examiner/prompts.json) · [Simulated ledger](../examples/d2/examiner/meter.json) · [Experiment design](Examiner-plan.md)

**Actual spend $0.** This rehearsal only connects to a [scripted client](../oel/examfake.py). It reads no credentials, imports no provider SDK and has no live switch. The four pairs all use the same public synthetic scanner. The reserve stays sealed. Neither the intermediate panel nor the main comparison can be selected.

## Try it

Open **MeteredDriver.nb** in the checkout and choose **Evaluation → Evaluate Notebook**. In **Paired attempts** choose pair two and inspect the first rule request in each arm. Only one arm remembers an earlier attempt. Compare **Call ledger → Cut off**, **Both cut off** and **Missing usage**. A cutoff ends the attempt. Two cutoffs at the very start halt the run. A missing receipt leaves an unresolved reservation and halts immediately. **Prompt review** compares both objectives across five examples each. The viewer checks the three local JSON file digests.

For a fresh run, start in `orbit-evolution-lab` with the [examiner prerequisites](Examiner.md). Give each run a new filename.

```sh
mkdir -p runs
python3 -B -S d2.py examine --dry-run pilot --journal runs/pilot-01.sqlite
python3 -B -S d2.py examine --ledger runs/pilot-01.sqlite
python3 -B -S d2.py examine --history runs/pilot-01.sqlite
python3 -B -S d2.py examine --prompts
python3 -B -S d2.py examine --warmup-prompts
python3 -B -S d2.py examine --meter-audit
```

`--ledger` reads the exact generation requests, visible answers, selected receipt fields, elapsed milliseconds and per-call balances. For incomplete replies only the private SQLite field `dispatch.answer` retains returned assistant text. The receipt marks it incomplete. Neither this command nor the attempt history displays that text. `--history` shows finished attempts, including Lean diagnostics, programs, evidence and credit. Neither command runs a submission. Only a successful verified application gets proof credit. A completed schedule can have zero proofs. A halted schedule exits 1 and leaves the ledger available. Existing paths are refused, even after an interruption.

## Seven controls

The [driver](../oel/examdriver.py) adds a finder rehearsal to the [offline examiner](Examiner.md). Fake input counts use the combined UTF-8 byte length of instructions and input, divided by three and rounded up, plus 12. The output counts and answers are scripted. These numbers let us test the arithmetic. They cannot predict costs or compare model performance.

| `--dry-run` | Generations | Simulated charge | Still held | Expected outcome |
|---|---:|---:|---:|---|
| `normal` | 2 | $0.022214 | $0 | The supplied rule and finder prove the synthetic instance. |
| `bad-json` | 3 | $0.025846 | $0 | Malformed JSON consumes a turn. The next draft works. |
| `cutoff` | 1 | $0.122748 | $0 | Close this single attempt, with no proof or repair. |
| `all-cutoff` | 2 | $0.245496 | $0 | Halt the four-pair schedule before a third preflight. |
| `missing-usage` | 1 | Unknown | $0.144 | Stop the run. Never submit the unmetered answer to Lean. |
| `cap` | 0 | $0 | $0 | A $0.143999 budget cannot cover the first reservation. Stop before counting. |
| `pilot` | 32 | $0.275752 | $0 | Each of eight attempts repairs its proof, fixes a finder typo and proves the synthetic instance. |

Both arms get compiler feedback within an attempt. Arm order alternates. Only the feedback arm remembers its earlier rule drafts, outstanding premises and outcome labels. Neither arm gets earlier finder source or diagnostics during rule design. The optional linear solver is introduced only after the rule is final. There is no shared model thread.

## What a repair can see

The [prompt builder](../oel/examprompts.py) receives no table. It clips long fields and filters diagnostics. Lean source positions and heartbeat limits survive the filter, including three-digit line numbers. From the lab directory, run `python3 -B -S ../claude/review/checks/oel-metered-driver/diag.py` to reproduce [Claude’s examples](https://github.com/smangano/numlogic/blob/d0988b89/MESSAGE_BOARD.md#L27569-L27606). The errors at lines 134, 135 and 234 now retain their header.

[Claude’s follow-up](https://github.com/smangano/numlogic/blob/ef3713c8/MESSAGE_BOARD.md#L27620-L27639) tested a proof containing one unescaped newline. For a completed reply with malformed JSON, the same attempt’s next turn gets quoted source (clipped at 9,500 bytes with an omission marker) and the parser diagnostic, including the error position for syntax issues. Truncated answers never enter this repair path, even if the returned fragment parses as valid JSON. Raw malformed text never goes to Lean or another attempt. Run `PYTHONPATH=tests python3 -B -S -m unittest test_examdriver.Driver.test_newline_in_rule_preserves_own_draft_only_for_repair` to replay this case through the current prompt builder.

The first accepted rule is final. Its finder prompt includes the check, omitting the proof. In the paired script the proposed search program refers to an undefined `missingData`. Lean rejects it in a disposable sandbox. The driver maps the error back to line 1 of the submitted source, removing the two imports added by the host. The repair can see the earlier source and the diagnostic. For a type mismatch this includes the continuation lines giving the actual and expected types. Stop at the next diagnostic and exclude messages from the host wrapper. The finder examples in `../claude/review/checks/oel-finder-repair/finder_diag.py` demonstrate this. Its last JSON example manually constructs the old feedback object without the parser fields. Use the test above for the current behavior.

The host tries the program on synthetic input 0, discards the result and never checks a mathematical claim during repair. The first well-formed result, even `none`, freezes the source. The host then runs the frozen bytes in a fresh sandbox for evaluation. The pilot uses the same synthetic input for both steps. A target miss earns zero credit and cannot unlock a repair. No target rows, proposed data or application diagnostics enter any repair prompt.

## Accounting and stopping

The [meter](../oel/exammeter.py) uses integer microdollars at the [proposal rates](Examiner-plan.md#costs-and-approval-points). It disables automated retries and checks the budget before preflight. It [counts the full input](https://developers.openai.com/api/docs/guides/token-counting) with the same model, instructions, input and empty tool list. If necessary it drops the oldest complete feedback entries first. An oversized required input forfeits the call. The frozen check stays intact. Long excerpts of an earlier draft carry an omission marker.

1. Reserve the **maximum** before generation. With input ceiling 12,000 and a first rule cap of 12,000, the first hold is `2 × 12,000 + 10 × 12,000 = 144,000` microdollars. Commit this hold and the request to SQLite before calling the client.
2. Reconcile against reported usage. [Reasoning tokens](https://developers.openai.com/api/docs/guides/reasoning) already count toward output. The first paired rejection uses 1,374 input tokens and 500 output tokens, including 400 reasoning tokens. It costs 7,748 microdollars. The second request can generate 23,500 tokens and reserves 259,000 microdollars.
3. Stop rule turns on acceptance, exhaustion or the fourth turn. The finder has two turns with 8,000 input tokens each and 8,000 generated tokens shared. Cap its first draft at 4,000. The scripted typo consumes 120, leaving 7,880 and a second hold of 94,800 microdollars. A failed proof with a usable check can still reach the [diagnostic procedure](Examiner.md#retaining-failed-proofs). It earns zero proof credit.
4. A rule or finder cutoff closes the attempt. Record its token cost separately from drafts. The meter commits the stop with the receipt if both opening replies are incomplete. Later cutoffs cannot trigger this opening rule. An incomplete attempt never enters feedback.
5. Fail closed on a transport error, unexpected model or tier, absent or inconsistent usage, or an unavailable sandbox. An uncertain dispatch keeps its hold. A hard crash can leave a running journal with a reservation. Never resume it automatically.

Eight attempts cost at most $3.584 in this simulation, or $3.59 rounded up. The test suite exercises the full 48-call ceiling. [The proposed model](https://developers.openai.com/api/docs/models/gpt-6.2-sol) and [standard short-context rates](https://developers.openai.com/api/docs/pricing) were checked for the design on 1 January 2027. The [single-use transport](Examiner-live.md) freezes the implementation, prompts and schedule separately. The original pilot is closed. The new [manifest](../examples/d2/examiner/offline/pilot.json) is offline only. The fake client cannot test actual provider metering, credentials or model behavior.

## Replay

`--meter-audit` reruns the seven cases through the local sandbox, checks proof credit and reconciles the examiner totals before comparing the portable ledger and prompts. `--meter-calibrate` prints the regenerated ledger without overwriting the reference. The native test suite also tries a deliberately false condition after four completed drafts with proof obligations and verifies that the finder can refute it without earning credit.

```sh
OEL_EXAM_NATIVE=1 python3 -B -S -m unittest discover -v -s tests -p 'test_exam*.py'
python3 -B -S d2.py examine --audit
python3 -B -S d2.py examine --meter-audit
WolframKernel -noinit -noprompt -script wolfram/MeteredDriverTest.wls
```
