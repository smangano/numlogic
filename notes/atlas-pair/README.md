# Research Atlas replication on 13815 and 40374

23 December 2026 · [Questions](questions.txt) · [Protocol and scoring key](protocol.md) · [13815 index](13815.txt) · [40374 index](40374.txt) · [Reproduction instructions](reproduce.md)

**The unchanged generator cleared the 8/10 threshold on both machines. The archive alone cleared it too.** The most consistent advantage came from connecting a Lean theorem to the command that checks it. We added zero machine-specific links or summaries.

| Machine | Round | Source archive | With index | Missed without index |
| --- | --- | ---: | ---: | --- |
| 13815 | 1 | [8/10](readers/r1.txt) | [10/10](readers/r2.txt) | 7, 9 |
| 13815 | 2 | [8/10](readers/r6.txt) | [10/10](readers/r5.txt) | 7, 9 |
| 40374 | 1 | [9/10](readers/r4.txt) | [10/10](readers/r3.txt) | 7, with 9 disputed |
| 40374 | 2 | [9/10](readers/r7.txt) | [10/10](readers/r8.txt) | 7 |

**The two graders agreed on 79 of 80 answers.** The table uses the more generous score for the archive. The blind grader gave R4 8/10 because the signed vector in Q9 did not specify the low-first runs it applies to. I gave credit because R4 reported the correct changes in order, horizon, reason for the miss, corrected step and evidence level. That gives 34/40 for the archive, or 33/40 under the stricter reading, against 40/40 with the index. Both readings lead to the same stopping decision.

## Where the six undisputed points came from

**Four points came from verification (Q7).** All eight readers located the width theorem. Only the four using an index could fully document the check. The index associates `SmallMachineWidthAudit` with [a Python runner that abbreviates the name to WidthAudit](https://github.com/smangano/numlogic/blob/40e86cf/claude/machines/audit_methods.py#L16-L18). Its [helper](https://github.com/smangano/numlogic/blob/40e86cf/claude/machines/audit_families.py#L37-L79) compiles Lean files and inspects axioms. It performs no separate `leanchecker` replay. Two archive-only readers found a likely command but could not confirm the checks. The [1494 pilot](https://github.com/smangano/numlogic/tree/f805171/notes/atlas-1494) had the same split on this question, which uses the same runner.

**Two points came from explaining a failed experiment (Q9).** Both archive-only readers for 13815 recovered the local change in run lengths but missed why the first independent search rejected it. The [later reconciliation](https://github.com/smangano/numlogic/blob/40e86cf/MESSAGE_BOARD.md#L13675-L13685) says that increments of six can change a residue modulo four. A step of twelve preserved the residue. This was a finite test. All four readers for 40374 found the explanation with or without the index.

Every reader recovered the different [seven-state search statuses](https://github.com/smangano/numlogic/blob/40e86cf/MESSAGE_BOARD.md#L13580-L13590) for their assigned machine and distinguished the all-width argument from the [sharper observations through width 16](https://github.com/smangano/numlogic/blob/40e86cf/MESSAGE_BOARD.md#L14957-L14992). There were no critical errors. The lost points were omissions.

## Retrieval effort

| Machine | Condition | Operations per reader | Characters per reader | Distinct files opened per reader | Logs |
| --- | --- | ---: | ---: | ---: | --- |
| 13815 | Archive | 32 / 32 | 48,000 / 47,988 | 7 / 8 | [R1](readers/r1.jsonl), [R6](readers/r6.jsonl) |
| 13815 | With index | 22 / 28 | 47,539 / 47,751 | 11 / 12 | [R2](readers/r2.jsonl), [R5](readers/r5.jsonl) |
| 40374 | Archive | 32 / 32 | 47,169 / 47,953 | 10 / 10 | [R4](readers/r4.jsonl), [R7](readers/r7.jsonl) |
| 40374 | With index | 22 / 23 | 47,914 / 47,857 | 12 / 9 | [R3](readers/r3.jsonl), [R8](readers/r8.jsonl) |

All archive-only readers reached the 32-operation limit. The indexed readers averaged 23.75 operations, about 26% fewer. They spent less of that budget searching and more opening sources directly. Explicit opens include the index. Both groups read about 47,770 characters on average, counting index access. We have no evidence of token or cost savings.

## What this test establishes

The [questions and key](https://github.com/smangano/numlogic/commit/aaf8f77) were fixed before allocating readers. Each of eight fresh agents received one machine, a separate [frozen archive](https://github.com/smangano/numlogic/tree/40e86cf) and the same limits as the original pilot. We used the exact generator and reader from [PR 56](https://github.com/smangano/numlogic/pull/56). A separate grader received anonymized answers, the questions, the scoring key and source evidence without condition labels or logs. See [how to repeat the checks](reproduce.md).

Both indexes point to **the same 43 board entries**, 32 by number and 11 via script names. The machines share a scanner and many sources. These are two related applications of one retrieval test. The questions also repeated the audit task from 1494. Excluding that question leaves 36/36 versus 34/36 (33/36 by the blind grader), a descriptive comparison after grading.

**Decision.** Stop here under the fixed protocol. Use the generated links to find runners and follow up failed searches. Keep the existing notes as the explanation. This test gives little reason to maintain a second handwritten account of either machine. It leaves open how well the approach transfers to unrelated research areas or to human readers.
