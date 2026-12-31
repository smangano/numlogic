# Can a model supply a proof rule the lab did not supply?

**Design for review only · 31 December 2026.** [Examiner](Examiner.md) · [Interactive costs](../wolfram/RuleExaminer.nb) · [Claude’s proposal](https://github.com/smangano/numlogic/blob/541970dd/MESSAGE_BOARD.md#L27248-L27272) · [Four revisions](https://github.com/smangano/numlogic/blob/4485c6d7/MESSAGE_BOARD.md#L27283-L27306). No provider client, key, model call, allocation or reserve access is part of this build. Sal must approve a separate pilot. Stop for review after each of two qualification stages. A successful stage never authorizes the next one.

## The decision

**Could a proposed rule give us a new route to an all-input bound?** A submission should invent the finite test, prove why it suffices and write a program to find evidence. We have got good at finding coefficients for a test someone else invented. That does not answer this question.

Score two outcomes separately.

1. **Method.** Did either proposer give a checked proof on a table the frozen portfolio misses, with a materially different proof rule? One qualifying family warrants an independent audit. A gain by either arm counts here.
2. **Feedback.** Did giving the same model OEL's diagnostics increase the number of such families at matched budgets? Report the paired wins, ties and losses, even if one side produced a useful idea. Three families can guide a next test but cannot establish a general advantage.

All thirty machines are public and already have proofs somewhere. Passing here is a rehearsal for discovery. A change of state names, a familiar trick from training or a forgotten public proof could all look new to this search. No claim of original mathematics follows. The reserve stays sealed throughout.

## Why compare with fresh attempts?

[Li and Li, §4.1 and Appendix D.6](https://arxiv.org/pdf/2610.22698#page=4) compare Lean repair with fresh retries under attempt and token budgets. In their setting a correct diagnostic need not beat starting again. [CircuitProver, Fig. 5](https://arxiv.org/pdf/2607.27259#page=7) separately varies proof guidance and the library. We hold library access fixed. Neither comparison tests the invention of a sufficient condition for these scanners. [FunSearch, Fig. 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC10794145/) supplies the precedent for separating a program proposer from its evaluator. Here the evaluator also demands a proof of the proposed condition itself.

## Costs and approval points

Proposed model **[gpt-6.2-sol](https://developers.openai.com/api/docs/models/gpt-6.2-sol)**, standard, medium reasoning, plain text via Responses. The [official rate table](https://developers.openai.com/api/docs/pricing) checked on 31 December 2026 lists $2 per million input tokens and $10 per million generated tokens for this request length. We budget uncached rates, without tools, priority, storage, web search, background jobs or discounts. These are model usage estimates in USD, excluding taxes and local hardware. Amount spent on the proposed experiment is **$0**.

| Stage per attempt | Maximum input | Maximum generated | Cost ceiling |
|---|---:|---:|---:|
| Generic rule and Lean proof | 12,000 | 24,000 | $0.264 |
| Search program for the frozen rule | 8,000 | 4,000 | $0.056 |
| Complete attempt | 20,000 | 28,000 | $0.320 |
| Matched pair | 40,000 | 56,000 | $0.640 |

| Last stage included | Cumulative pairs | Maximum calls | Cumulative model cost |
|---|---:|---:|---:|
| Current offline work | 0 | 0 | $0.00 |
| Synthetic pilot | 4 | 16 | **$2.56** |
| Intermediate public panel | 8 | 32 | **$5.12** |
| Main comparison | 32 | 128 | **$20.48** |

The intermediate stage adds $2.56 and the comparison adds $15.36. Each arm supplies at most one program per pair. Running that program on all 13 intermediate tables is local work. The rule allowance includes reasoning and is three times the original limit. Source files still have byte limits. Inspect the [static schedule](../oel/examcalibration.py) with `python3 -B -S d2.py examine --plan` or calculate a prefix with `python3 -B -S d2.py examine --budget 8`. The notebook's sliders have no effect on approval or on any process.

Before any future run, recheck prices and model availability, pin the model snapshot if available, record the returned model ID, freeze prompts, examiner revision, arm order, and the complete public schedule. Stop for reapproval on any change to the model or rates. Only a separately approved driver may send data. It must [count the full input and cap all output including reasoning](https://developers.openai.com/api/docs/guides/token-counting), reserve the worst-case cost before dispatch, disable automatic retries and reconcile usage. Count incomplete responses, invalid JSON, resource failures and rejections against the same slot. A rejected rule forfeits its search call. Neither unused tokens nor a skipped call buys a new draw. Abort on missing usage, an unavailable sandbox, toolchain drift or a budget overrun risk. These are requirements for the future driver. This offline calculator cannot enforce billing.

## Paired trial

**Freeze the direct comparison.** Use the [certificate list](../examples/d2/examiner/report.json) as the minimum bar. It includes the D2.22a linear program, its reviewed extensions, D2.22b's successful reader splits, the D2.22c block proof and the D2.22d combined search. Claude located three further price proofs for 17169, 40374 and 13815. All three now replay in the examiner. The floor is **23 prices plus one block, covering 24 of 30**. This removes family 035015 entirely. The intermediate panel overlaps the price controls. Preserve the historical outcomes of the more restricted searches. This is a fixed coverage baseline with historical compute, so there is no equal-cost efficiency claim against the portfolio. Do not count the synthetic combined example in the score. If the reviewers identify an existing direct proof of the same kind before launch, extend and refreeze this baseline first.

**Two model arms.** Each uses the same pinned model, Lean 4.29, base library, output format, attempt counts and dollar allowances. Use independent requests, no shared thread or automatic history. Balance which arm goes first within each stage and each main table. Keep every prompt, response, error class, frozen rule hash, search program hash, per-table outcome, test result, elapsed time and token bill. Give a fresh request to the retry arm each time. Within a family the feedback arm may additionally see its previous proposed rule and search source, unresolved premises, sanitized Lean diagnostics and finite check outcomes. No human edits, hints from the other arm, copied successful controls or extra repair attempts. Cap history within the same token budget, truncating oldest attempts first. Report both actual cost and results at the smaller realized arm spend, comparing complete prefixes of attempts with no cherry-picking.

**Information barrier.** The first call gets the exact scanner definitions, available elementary lemmas, evidence type, fixed conclusion, resource limits and schema. No machine numbers, rows, repository location, reference techniques or solved examples. Distinguish a Lean type error from a true but useless implication. After acceptance, the second call receives its own check, the table format, the [finder interface](Examiner.md#search-programs) and the generic linear solver contract. Omit the proof from this prompt. If the check and required instructions exceed the input cap, record a context failure and forfeit the call. The model writes a Lean function before seeing any numerical table. The host freezes the exact source bytes, runs it on each assigned table in isolation, then checks any returned integers against the original theorem. A rule that computes its own witness may return `some []`. One program can try many certificates locally. No new model calls, proof revisions or answer-dependent edits within a pair.

For feedback, remove rows, IDs, evidence values and copies of the goal instantiated at a particular table from later rule prompts. Feedback on earlier applications is a signal about those tasks, so record that exposure and never describe later rules as blind to the family. Both arms see the same public interface. No network tools, repository access or access to the control modules. The search path always uses the bare rule library. Require `--bare` during first-call screening and pass the accepted digest via `--expect-digest` for the second stage.

## Schedule and decisions

- **Pilot, four pairs.** Target an anonymous synthetic scanner with all output bits zero. Hide the example proof. Use fresh first attempts and then up to three matched retries. Require at least one complete two-stage kernel proof in either arm, successful rejection of all hostile controls, correct cost accounting and no isolation fault. Inspect the failure funnel. Stop even on success and show Sal the logs. If this fails, fix the interface or the proposal format before reconsidering a harder trial. Passing is worth zero discovery points.
- **Intermediate, four additional pairs.** Reset history. Use one frozen rule and one unchanged program per arm per pair on [Claude’s 13 known successes](../../claude/review/checks/oel-examiner/README.md). Retain all 13 outcomes, including misses and resource failures. Require at least one verified instance in either arm across the four pairs, with the same isolation and accounting checks as the pilot. Any sound rule qualifies here. These cases have short proofs, so failing them points toward the language, search or proposal process. Our supplied positive control proves all 13. It cannot qualify a model. Stop for review even if the model succeeds.
- **Main comparison, 24 additional pairs.** Start each family with empty history and allocate eight matched pairs per family. Alternate between its two members, giving each four pairs. The assignment is fixed even if the method succeeds early. Count families once each. These six machines already have individual proofs outside the tested portfolio.

| Family | Ordered public tasks for both arms |
|---|---|
| 031530 | 5022, 28935 |
| 034015 | 13814, 40338 |
| 034115 | 13820, 40554 |

**Pass mark for a useful lead.** A generic rule and a concrete instance must both replay from scratch. A reviewer blinded to arm must identify the new step, try to translate it into the known controls and compare against the existing table-specific proof. Charge changes, relabellings, window lengths, table lookups, dormant branches and renamed combinations do not qualify. Reject rules that effectively hard-code a target, even if their implications are valid. Record any ambiguity as unresolved. Test applicability to a second family before proposing a transfer claim. A partial lemma can be preserved for later review but earns no pass here.

**Stop after 32 pairs at the latest.** A useful candidate triggers the repository's immediate prior-art and independent-review pause before follow-up work. If there are no successes, report counts of parsed rules, sound implications, useful tests, completed proofs and distinct audited improvements in both arms. Failure at elaboration means little about mathematical creativity. Sound rules with no instances indicate an application or selection problem. Completed proofs all covered by earlier methods give evidence against scaling this proposer and interface. None of those conclusions rules out machine discovery in general. No automatic escalation, release of the reserve or launch of the paused D2.23 memory comparison.
