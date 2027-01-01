# Rehearsing the metered model trial

[Wolfram notebook](../wolfram/MeteredDriver.nb) · [Draft prompts](../examples/d2/examiner/prompts.json) · [Simulated ledger](../examples/d2/examiner/meter.json) · [Experiment design](Examiner-plan.md)

**Actual spend $0.** This driver only connects to a [scripted client](../oel/examfake.py). It reads no credentials, imports no provider SDK and has no live switch. The four pairs all use the same public synthetic scanner. The reserve stays sealed. Neither the intermediate panel nor the main comparison can be selected.

## Try it

Open **MeteredDriver.nb** in the checkout and choose **Evaluation → Evaluate Notebook**. In **Paired attempts** choose pair two and inspect the first rule request in each arm. Only one arm remembers an earlier attempt. Compare **Call ledger → Cut off** and **Missing usage**. One has a bill and no usable proposal. The other has an unresolved reservation. **Prompt review** shows the four draft examples. The viewer reads the two checked-in JSON files locally and will reject a file whose digest changed.

For a fresh run, start in `orbit-evolution-lab` with the [examiner prerequisites](Examiner.md). Give each run a new filename.

```sh
mkdir -p runs
python3 -B -S d2.py examine --dry-run pilot --journal runs/pilot-01.sqlite
python3 -B -S d2.py examine --ledger runs/pilot-01.sqlite
python3 -B -S d2.py examine --history runs/pilot-01.sqlite
python3 -B -S d2.py examine --prompts
python3 -B -S d2.py examine --meter-audit
```

`--ledger` reads the exact generation requests, visible answers, selected receipt fields, elapsed milliseconds and per-call balances. Incomplete answers are discarded. `--history` shows finished attempts, including Lean diagnostics, programs, evidence and credit. Neither command runs a submission. Only a successful verified application gets proof credit. A completed schedule can have zero proofs. A halted schedule exits 1 and leaves the ledger available. Existing paths are refused, even after an interruption.

## Six controls

The [driver](../oel/examdriver.py) follows the same turn limits, proof checks and finder protocol as the [offline examiner](Examiner.md). Fake input counts use the combined UTF-8 byte length of instructions and input, divided by three and rounded up, plus 12. The output counts and answers are scripted. These numbers let us test the arithmetic. They cannot predict costs or compare model performance.

| `--dry-run` | Generations | Simulated charge | Still held | Expected outcome |
|---|---:|---:|---:|---|
| `normal` | 2 | $0.021846 | $0 | The supplied rule and finder prove the synthetic instance. |
| `bad-json` | 3 | $0.025346 | $0 | Malformed JSON consumes a turn. The next draft works. |
| `cutoff` | 1 | $0.242664 | $0 | All 24,000 rule tokens used. Even a valid-looking partial answer earns zero. |
| `missing-usage` | 1 | Unknown | $0.264 | Stop the run. Never submit the unmetered answer to Lean. |
| `cap` | 0 | $0 | $0 | A $0.263999 budget cannot cover the first reservation. Stop before counting. |
| `pilot` | 24 | $0.244944 | $0 | Eight scripted rejections, eight repairs and eight applications. |

Both arms get compiler feedback within an attempt. Arm order alternates. Across attempts only the feedback arm sees its own earlier proposals, obligations, programs and outcome labels. There is no shared model thread. The [prompt builder](../oel/examprompts.py) sees no table. It projects the allowed fields, bounds the text and filters diagnostics on the last generic proof. The finder gets the final check without its proof. The three follow-up prompt examples use unresolved names to illustrate the format without providing a worked solution.

## Accounting and stopping

The [meter](../oel/exammeter.py) uses integer microdollars at the [proposal rates](Examiner-plan.md#costs-and-approval-points). It disables automated retries and checks the budget before preflight. It [counts the full input](https://developers.openai.com/api/docs/guides/token-counting) with the same model, instructions, input and empty tool list. If necessary it drops the oldest complete feedback entries first. An oversized required input forfeits the call. No source is silently shortened in the finder request.

1. Reserve the **maximum** before generation. With input ceiling 12,000 and remaining rule allowance 24,000, the first hold is `2 × 12,000 + 10 × 24,000 = 264,000` microdollars. Commit this hold and the request to SQLite before calling the client.
2. Reconcile against reported usage. [Reasoning tokens](https://developers.openai.com/api/docs/guides/reasoning) already count toward output. The first scripted rejection uses 1,332 input tokens and 500 output tokens, including 400 reasoning tokens. It costs 7,664 microdollars. The second request can generate 23,500 tokens and reserves 259,000 microdollars.
3. Stop the rule turns on acceptance, exhaustion or the fourth turn. The single finder has an independent 8,000 input and 4,000 output allowance. A failed proof with a usable check can still reach the [diagnostic procedure](Examiner.md#retaining-failed-proofs). It earns zero proof credit.
4. Fail closed on a transport error, unexpected model or tier, absent or inconsistent usage, or an unavailable sandbox. An uncertain dispatch keeps its hold. A hard crash can leave a running journal with a reservation. Never resume it automatically.

Eight attempts cost at most $3.136 in this simulation, or $3.14 rounded up. [The proposed model](https://developers.openai.com/api/docs/models/gpt-6.2-sol) and [standard short-context rates](https://developers.openai.com/api/docs/pricing) were checked for the design on 1 January 2027. A live trial would still require prompt review, a separately authorized transport, fresh confirmation of the model identifier and prices, a frozen revision and Sal’s explicit spending approval. The fake client cannot test actual provider metering, credentials or model behavior.

## Replay

`--meter-audit` reruns the six cases through the local sandbox, checks proof credit and reconciles the examiner totals before comparing the portable ledger and prompts. `--meter-calibrate` prints the regenerated ledger without overwriting the reference. The native test suite also tries a deliberately false condition after four incomplete proofs and verifies that the finder can refute it without earning credit.

```sh
OEL_EXAM_NATIVE=1 python3 -B -S -m unittest discover -v -s tests -p 'test_exam*.py'
python3 -B -S d2.py examine --audit
python3 -B -S d2.py examine --meter-audit
WolframKernel -noinit -noprompt -script wolfram/MeteredDriverTest.wls
```
