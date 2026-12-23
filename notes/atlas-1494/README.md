# Research Atlas pilot on machine 1494

23 December 2026 · [Frozen repository](https://github.com/smangano/numlogic/tree/40e86cf49f902dbe0de6776f601df9f08ab65833) · [Generated index](INDEX.txt) · [Questions](questions.txt) · [Scoring key](protocol.md) · [Reproduce](reproduce.md)

**Both readers using the generated index answered all ten questions correctly. Neither needed a hand-added link or a new summary.** The two readers using the repository alone scored 9 and 7. The largest practical difference was finding out what a Lean audit actually checked.

## Results

Each reader started with an empty conversation history and the same frozen source. We ran two pairs and reversed launch order for the second pair. The indexed readers had to consult the index. Everyone had to cite the original evidence. The [protocol and answer key](https://github.com/smangano/numlogic/commit/8e5b237132556865510a1c174779b23f1f96021a) were committed before generating the index. A separate grader scored color-coded answer sheets without the conditions or search logs. We agreed on all 40 scores.

| Round | Material | Answers | Missed | Operations | Characters | Files opened | Log |
| --- | --- | ---: | --- | ---: | ---: | ---: | --- |
| 1 | Repository | [9/10](readers/r1.txt) | 7 | 32 | 47,998 | 7 | [R1](readers/r1.jsonl) |
| 1 | With index | [10/10](readers/r2.txt) | None | 23 | 47,919 | 9 | [R2](readers/r2.jsonl) |
| 2 | With index | [10/10](readers/r3.txt) | None | 25 | 47,576 | 9 | [R3](readers/r3.jsonl) |
| 2 | Repository | [7/10](readers/r4.txt) | 7, 8, 10 | 32 | 47,988 | 7 | [R4](readers/r4.jsonl) |

The index reduced the mean number of retrieval operations from 32 to 24 in this test. **All four readers consumed more than 99% of their 48,000-character allowance.** The indexed readers opened eight distinct source files plus the index, compared with seven source files each for the other readers. Searches count as operations but a file appearing in a search result does not count as an explicit open. Both unindexed readers reached the 32-operation limit. The data give no basis for claiming token, time or monetary savings.

## Where the answers differed

**7. What does the width audit verify?** R1 identified the command and compilation step but left two checks unresolved. R4 located the Lean module alone. Both indexed readers found the [runner](https://github.com/smangano/numlogic/blob/40e86cf/claude/machines/audit_methods.py#L16-L18) and its [helper](https://github.com/smangano/numlogic/blob/40e86cf/claude/machines/audit_families.py#L37-L79). The command compiles the modules and inspects the theorem dependencies with `#print axioms`. It does no separate `leanchecker` replay. The generator recognizes abbreviated module names such as `WidthAudit` in a runner's list of checks.

**8. How far did the price search go?** R4 left this unanswered. The [single report](https://github.com/smangano/numlogic/blob/40e86cf/MESSAGE_BOARD.md#L13580-L13589) covers multiple machines. For 1494 it excludes up to six states at each of one through six ticks and seven states at one tick. The index points to both lines of the report.

**10. Is there an all-width obstruction?** R4 recovered the eight-cell search alone. R1 located the independent review and explained the stronger result, earning full credit even though it only read the opening of the review. The [review](https://github.com/smangano/numlogic/blob/40e86cf/MESSAGE_BOARD.md#L14957-L15004) refers to a group of seven without naming 1494. The [checker it cites](https://github.com/smangano/numlogic/blob/40e86cf/claude/review/checks/no_lock_any_width.py#L29-L30) lists 1494. Both indexed readers opened the review. The generator follows script names from machine mentions to board entries. This gave 44 direct matches and 19 indirect candidates. An indirect match needs checking.

All four readers distinguished the [superseded four-cycle conjecture](https://github.com/smangano/numlogic/blob/40e86cf/notes/small-machines.md#L65-L105) from the input sweep, and the [matrix search timeout](https://github.com/smangano/numlogic/blob/40e86cf/MESSAGE_BOARD.md#L14623-L14626) from completed negative searches. None treated a bounded result as a general theorem. The four lost points were omissions.

## Decision

The stopping rule required both indexed readers to reach 8/10 without a critical error. **Stop here.** We ran no third condition and created no machine-specific metadata. The existing proof notes, corrections and records of failed attempts were written by people and agents. The index works because those sources already exist.

This pilot tests retrieval of documented facts. It does not test whether a reader can synthesize a new proof strategy. We knew about the missed seven-machine review when designing the generic script-link rule. The generator accepts a tree and a number and uses no question text, but 1494 was a development case. Four runs from one model family on one question set cannot establish a general effect. Before committing to an Atlas-wide editorial workflow, use the generator unchanged on a machine outside this pilot.
