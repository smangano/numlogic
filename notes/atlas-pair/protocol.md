# Atlas replication on 13815 and 40374

## Frozen design

This is a documentation retrieval check following the [1494 pilot](https://github.com/smangano/numlogic/tree/f805171/notes/atlas-1494). Use the exact [generator](https://github.com/smangano/numlogic/blob/f805171/tools/atlas_index.py) and [reader](https://github.com/smangano/numlogic/blob/f805171/tools/atlas_reader.py) from f805171 over the same [40e86cf archive](https://github.com/smangano/numlogic/tree/40e86cf). The generator was previously smoke-tested on these codes for counts and line references only. Lock the questions and key before generating either study supplement and before recruiting readers.

Give each of eight fresh agents the same [ten questions](questions.txt), replacing CODE with exactly one machine number. Use no inherited history and the default model settings. Readers are instructed to access only their assigned archive via the logged reader. This is instruction isolation, not a security sandbox. Each has 32 operations, 48,000 total returned characters and at most 4,000 per operation. Questions and budget footers are free. Count distinct files explicitly opened, including INDEX.txt. Text searches count as operations. Use separate archives and logs. No web, other agents, live workspace, answer key or chat history for readers. Each can only write its own final answer.

| Round | Machine | First reader | Second reader |
| --- | --- | --- | --- |
| 1 | 13815 | r1 archive | r2 indexed |
| 1 | 40374 | r3 indexed | r4 archive |
| 2 | 13815 | r5 indexed | r6 archive |
| 2 | 40374 | r7 archive | r8 indexed |

The indexed condition adds only the generated INDEX.txt for the assigned code and a direction to consult it. No manual pointers, changes to the generator or additional condition. Do not expose the study materials in the archive. Use original evidence for credit, not the index.

Grade one point per answer only when every requested item is correct, scoped and sourced. Allow equivalent wording and evidence. Flag a bounded result promoted to a theorem or a superseded claim presented as current as a critical error. An independent grader gets only the questions, scoring key, anonymized replies and evidence. Record disagreements. Report every score, missed question and effort metric. Assess each machine separately. As in the pilot, require both indexed readers to score at least eight with no critical error for a pass. If both unindexed readers also pass, passing alone does not justify an index. Stop after the eight readers. These are related machines with many shared sources and questions, not independent samples of the wider library.

## Key for both sheets

All line numbers refer to 40e86cf. In paired answers below the order is **13815, then 40374**. Readers need only the assigned machine, except for the explicit relationship in Q2.

1. Does every finite input eventually cycle? Open. 12 tables, 10 representatives. See `notes/small-machine-methods.md:36-38`, `notes/small-machine-families.md:18-33,100` and `lean/SmallMachine40338Census.lean:13-23`.
2. 40374 is the scanner of 13815 started in C (13815 starts in A). In ordinary high-first writing, forbid a maximal run of exactly two ones followed by a zero. The least missing output is 6. See `MESSAGE_BOARD.md:15006-15008`, `claude/review/checks/pair_13815_40374.py:7-8` and `notes/small-machine-arithmetic.md:134-138,158`.
3. All nonnegative seeds below 2^17. For 13815, seven cycles (one each of lengths 2 and 13, five of length 15), entry by n+3. For 40374, sixteen cycles (one each of lengths 1 and 9, fourteen of length 10), entry by n+4. No general theorem from these data. See `MESSAGE_BOARD.md:15006-15010,15051`.
4. (2,12) or (5,25) respectively. The two inputs have the same low bit and merge after one tick. See `lean/SmallMachineFamilies.lean:95-124`, `partition` and `lost`. Accept the partition and equivalent named all-tick conclusion such as `parity_split`.
5. For 13815 require 390 from 2,13,15. For 40374 require 90 from 1,9,10. If a least period does not divide the proposed period, strict descent is required around the whole cycle. See `notes/open-machine-comparison.md:26-57`.
6. Delay 0–3, gap 1–4, floor 0–6, reduced to W(3,3,6) and W(3,4,6), comparing tick 3 with ticks 6 and 7 at floor 6. Same start for both, 48 or 432 respectively. `lean/SmallMachineWidthAudit.lean:13-17,67,81-102`, `outside`. Also `notes/small-machine-methods.md:46,55-61,71,82,96-107`.
7. `python3 -B claude/machines/audit_methods.py` or equivalent. Builds the Lean modules, inspects axioms, no separate leanchecker replay. See `claude/machines/audit_methods.py:1-4,16-18,69-74,128-132` and `claude/machines/audit_families.py:37-79`.
8. Through six states for each of 1–6 ticks. Seven states at one tick was negative for 13815, still queued or pending for 40374. See `MESSAGE_BOARD.md:13580-13590`. Later claims alone do not address this historical question.
9. On the four runs 0^a 1^b 0^c 1^d, the changes are (−4,+4,−4,+4) in four ticks. The original step of six broke residue classes modulo four. The rerun used 12. Finite checks only. See `MESSAGE_BOARD.md:13675-13685`.
10. At most k by the written argument. The constant row emits 1, cannot be entered from outside on 1 and excludes initial state A. Each safe tick forces a longer run of high ones until safety is impossible. Accept equivalent explanation. The observed maxima for k=1 through 16 were ceil(k/3) for 13815 and floor((k+1)/3) for 40374, with no claim of proof of these formulas. See `MESSAGE_BOARD.md:14910-14911,14957-14992`.
