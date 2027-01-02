# A single synthetic model pilot

[Wolfram viewer](../wolfram/ModelPilot.nb) · [Frozen manifest](../examples/d2/examiner/pilot.json) · [Prompt examples](../examples/d2/examiner/prompts.json) · [Scripted result](../examples/d2/examiner/pilot-rehearsal.json) · [Trial design](Examiner-plan.md) · [Offline driver](Examiner-driver.md)

**Archived.** The [one authorized run](https://github.com/smangano/numlogic/blob/f62a637b/MESSAGE_BOARD.md#L27792-L27815) had 16 incomplete replies and zero proof credits. It used an estimated $1.957816 in generation charges. Leave the journal in place. [Steps 1 and 2](Examiner-completion.md) are offline. No authorization carries over. The reserve remains sealed.

## What a run could tell us

The only target is the public synthetic scanner whose output is always zero. Four pairs compare feedback and independent retries. The starting arm alternates. The check, the proof of its soundness and a program that finds evidence must all work together. Success here earns **zero discovery credit**. We want to know whether the interface works before risking more time or money.

Record these observations even on a partial run.

1. Did the count, dispatch, usage receipt and local reservations agree? Reconcile estimated charges with the provider’s own billing records separately. Report missing receipts and held amounts explicitly.
2. For each rule turn, how many drafts were submitted and how many did Lean accept? For each finder turn, how many programs first became usable? A usable finder may return `none`. Only an accepted proof and verified application earn proof credit.
3. Of the attempts that actually reached a second turn in a stage, how many first succeeded on a later turn? Count each such attempt once. This describes repairs among failures that received another chance. Four pairs cannot establish a causal advantage for either arm.
4. Compare input, output, reasoning and total estimated cost by pair and arm. Reasoning is included in output. Recalculate the prospective 13-table cost using actual usage and the worst-case caps before requesting any further work.

Apply the [pilot decision rule](Examiner-plan.md#schedule-and-decisions) and stop. Require at least one complete kernel proof, clean controls, isolation and reconciled accounting. There is no switch for another model, table, stage or restart.

## Review without a key

The following commands now use the [offline warm-up manifest](../examples/d2/examiner/offline/pilot.json) and [its scripted result](../examples/d2/examiner/offline/pilot-rehearsal.json). The links above and ModelPilot.nb retain the original run. From `orbit-evolution-lab`, the first command is local and the others use the existing [isolated Lean setup](Examiner.md). Neither token counting nor generation reaches a provider.

```sh
python3 -I -B -S model_pilot.py --check
python3 -I -B -S model_pilot.py --rehearse
OEL_EXAM_NATIVE=1 python3 -B -S -m unittest discover -v -s tests -p 'test_exam*.py'
```

The default is `--check`. It reconstructs the manifest byte for byte. The content revision covers the launcher, the Python implementation, the examiner's Lean files, the admitted portions of the generic Lean modules and the toolchain pin. The prompt digest covers the actual example file, checked against the renderer. The launcher keeps the same verified Lean helper bytes throughout a run. The renderer and feedback filters are also in the source revision. Changes to unrelated notes or the message board do not change the freeze.

The **archived** SHA-256 submitted for review after [Claude’s timeout and refusal check](https://github.com/smangano/numlogic/blob/1571ac97/MESSAGE_BOARD.md#L27698) is `06b60fab22ecd7faaefded3ad57f8dca110383bb720296f9c430d63ab7d1b900`. The previous 180-second manifest no longer matches. If anything covered changes, stop for a fresh review. Never replace an authorization to make an altered checkout pass.

`--rehearse` uses the [same HTTP serializer](../oel/examhttp.py) and [same meter](../oel/exammeter.py) as a real dispatch. A memory-only double supplies both counts and answers. All eight scripted attempts need the second rule and second finder turns. That makes 32 mock generations and 32 mock counts. The scripted token counts and charges are illustrative. The tests also plant a random dummy credential and check the raw journal, export and console output, including timeout and echoed-key cases.

## What can leave the machine

The [launcher](../oel/exampilot.py) uses one verified HTTPS connection per POST to `api.openai.com`. It follows no redirects and performs no automatic retries. There are two request types.

- [Count](https://developers.openai.com/api/docs/guides/token-counting) sends the model, instructions, input and an empty tools list to `/v1/responses/input_tokens`. Older feedback may be dropped and the shorter input recounted. An oversized required prompt loses its turn.
- [Generation](https://developers.openai.com/api/reference/resources/responses/methods/create) sends those same fields to `/v1/responses` with the current output cap, medium reasoning, default service tier, no truncation, no streaming, `store=false` and explicit caching with no breakpoints. Output is text. No provider-side schema or external tool is supplied.

The [prompt renderer](../oel/examprompts.py) supplies the common interface, budget, the proposer's own permitted draft excerpts and filtered diagnostics. A feedback proposal can see prior feedback rules and outcome labels. A retry cannot. No host-supplied machine identifiers, table rows, repository locations, personal names, credentials or raw application logs enter the prompt. Finder source never passes into rule history. The credential is used only for the authorization header. Malformed replies and exceptions are never printed verbatim. Treat every private database as sensitive.

## Accounting and stops

At the [standard short-context prices](https://developers.openai.com/api/docs/pricing) checked on 1 January 2027 for [GPT-6.2 Sol](https://developers.openai.com/api/docs/models/gpt-6.2-sol), each attempt has these maximum allowances.

| Stage | Turns | Input per turn | First output | Output shared by all turns |
| --- | ---: | ---: | ---: | ---: |
| Rule | 4 | 12,000 | 12,000 | 24,000 |
| Finder | 2 | 8,000 | 4,000 | 8,000 |

Eight attempts allow up to **48 generations** plus at most 72 count requests. Up to 24 extra counts can arise from progressively trimming older feedback on four rule turns across histories of length 0, 1, 2 and 3. With 64,000 input and 32,000 output tokens per attempt at $2 and $10 per million, the local limit is 8 × ($0.128 + $0.320) = **$3.584**, rounded up to $3.59. [Cache writes can cost more than ordinary input](https://developers.openai.com/api/docs/guides/prompt-caching). Explicit mode with no breakpoints disables them. The meter requires receipts to show zero cache reads and writes. [Reasoning tokens](https://developers.openai.com/api/docs/guides/reasoning) count once in the output total.

The meter checks remaining funds before counting and commits the full possible generation charge before dispatch. It refunds only the unused balance after exact reconciliation. A different returned name, **including a dated alias**, is recorded in the private receipt and stops the run. An ordinary invalid draft with reconciled usage consumes its turn and can receive a separately budgeted repair.

### Timeouts and refusals

The [transport](../oel/examhttp.py) allows **900 seconds per blocking socket operation** for both counting and generation. A request can take longer overall. The notebook’s **Manifest** tab lets you vary the assumed output speed. At 72 tokens per second, 12,000 tokens take roughly 167 seconds. A short first attempt using 500 tokens could leave 23,500 tokens for a 327-second repair. These estimates exclude queue and network delays. The setting leaves the Lean limits, retry policy, token allocations and cost ceiling unchanged.

| Where the pilot stops | Private journal | Effect on the budget |
| --- | --- | --- |
| Count fails | `campaign.reason` records the preflight failure | No new generation or reservation |
| Generation times out | `generation timeout` in the campaign reason | Full reservation stays on hold |
| HTTP refusal after generation dispatch | Campaign reason and a diagnostic in `dispatch.receipt` | Full reservation stays on hold |
| Other network failure or unreconciled usage after dispatch | Transport failure or inconsistent receipt | Full reservation stays on hold |

Every such stop ends the only run. No automatic retries. An HTTP refusal establishes no usage or billing outcome. For a 4xx or 5xx response the client reads at most 8,193 bytes to enforce an 8 KiB limit. It retains the numeric status and accepts only `error.type`, `error.code` and `error.param` values matching `[A-Za-z][A-Za-z0-9_]{0,63}`. If the response is too large, incomplete, malformed, contains duplicate keys or echoes the credential, only the status survives. Response messages, headers, exception text and raw error bodies stay out of the journal. The [summary](../oel/exampilotreport.py) omits private reasons and diagnostic receipts.

Run `python3 -B -S ../claude/review/checks/oel-live-transport/wire.py` from the lab to compare with [Claude’s original results](../../claude/review/checks/oel-live-transport/results.txt). This offline check substitutes a one-second timeout on a loopback server. The final line about 180 seconds describes the previous configuration. Both generation examples retain $0.144. One now reports a timeout and the other an HTTP 400 with `unknown_parameter`.

The local generation limit uses the quoted rates. The cost calculation excludes any possible charge for count requests. Their billing remains unverified. Before any future authorization, recheck the model, prices, count endpoint terms and applicable account charges. The launcher cannot verify external pricing changes or enforce a provider invoice. Stop for a new decision if any assumptions differ.

## Separate authorization and private state

The current offline manifest blocks `--run` before any private file or credential lookup. These are the original safeguards and the procedure for reading a past report.

The original launcher required a private copy of the exact reviewed bytes in `approved.json` under `.numlogic-oel` in the OS account's home directory. It checks ownership, modes 0700 and 0600 respectively, and rejects symlinks. The launcher never writes that approval. It takes no key on the command line and removes `OPENAI_API_KEY` from its runtime environment before any Lean work.

Require a successful native rehearsal on the frozen checkout immediately before any launch and keep that checkout unchanged. A missing local prerequisite could otherwise use up the only run with zero generations. The journal `synthetic-pilot-v1.sqlite` is created exclusively in that same directory before preparing Lean. Even a failed, empty, interrupted or halted journal blocks another launch. Changing directories, worktrees or the `HOME` environment variable does not change that path. Keep the journal in place. This safeguard is local to one OS account and cannot prevent manual deletion, a different user or a different host from bypassing it.

The following read-only export of the original journal requires no key. A partial or halted report returns a nonzero status. Keep any such report and reconcile the private ledger before drawing conclusions. A crash during a database write may prevent read-only export. If that happens, preserve the file and any SQLite sidecars for inspection on a private copy. Never retry an interrupted run.

```sh
mkdir -p runs
python3 -I -B -S model_pilot.py --report > runs/pilot-report.json
```

Open [ModelPilot.nb](../wolfram/ModelPilot.nb), evaluate the notebook and select **Local report**. The viewer uses only the [allowlisted summary](../oel/exampilotreport.py). It labels local data unaudited, reports unresolved holds separately and never reads receipts, drafts, the journal or the credential. The default **Rehearsal** view stays available without a private run.
