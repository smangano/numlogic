# 1494 retrieval pilot · protocol and sealed scoring key

Freeze the source at [40e86cf](https://github.com/smangano/numlogic/tree/40e86cf49f902dbe0de6776f601df9f08ab65833). This excludes the later pilot discussion. Commit this file and the [questions](questions.txt) before generating the index or recruiting readers. This is a documentation test, with the original design reviewed [on the board](https://github.com/smangano/numlogic/blob/40e86cf/MESSAGE_BOARD.md#L15154-L15248).

## Design

Use fresh agents without inherited conversation, each with the same ten questions, tools, default model settings and search budget. Give them only a text search, file listing and numbered line reader over the frozen archive. No web, Git history, other readers, answer key or live workspace. They are instructed to use the interface exclusively. This is protocol isolation, not an operating system sandbox.

- A gets the archive, including existing scripts as text.
- B gets the same archive plus a generated, question-independent machine index. Only the machine code is supplied to the generator. No handwritten links or summaries. Show readers how to open it. Require that B consult it.
- Use two independent readers per condition in two paired rounds. Reverse launch order for round two. Limit each to 32 retrieval operations and 48,000 returned text characters (at most 4,000 per operation), whichever comes first. Log operations, returned characters and distinct files opened via the line reader separately from search hits. Count index access against the same limits. These are proxies for reader effort. Do not estimate token savings from them.
- Score each answer 0 or 1 against the key below. Require all requested facts, correct scope and a checkable source for each material claim. Equivalent evidence counts. No partial credit. A wrong claim elsewhere cannot earn credit for a missing answer. Flag as critical any promotion of a bounded result to a theorem or use of a superseded claim as current.
- Stop curation if **both** B readers reach at least 8/10 without a critical error. If not, add only one missing source pointer per distinct failed B question where possible, without supplying answers. Record the actual additions. Repeat with two fresh readers in C using those pointers plus B. Stop after C even if incomplete. Count pointers and recovered questions. If B passes, report whether any residual errors suggest optional pointers, without testing them.
- Report A as well as B. If A already passes, the accuracy threshold alone cannot justify an index. Compare common misses and effort. This small, single-machine diagnostic cannot establish general superiority or the absolute minimum curation. Grade after the four replies. Save answers, metrics and rationale. Keep the key out of each reader's snapshot.

## Key at 40e86cf

Paths and line numbers below refer to the frozen tree. Alternative sources supporting the same claims are acceptable.

1. Eventual cycling of **every finite input** remains open. 12 tables, 10 representatives. See `notes/small-machines.md:73` and `lean/SmallMachine40338Census.lean:13-23`.
2. Low first, copy through a 1, flip the next bit, flip one more if that next input was 0, repeat, drop the low output. 1494 starts copying, 14031 and 18015 start at the first and second flip. See `notes/small-machines.md:57-63`.
3. Four on all inputs below 2^21. The global four-cycle claim is false. Supply a concrete later counterexample or finding, e.g. 14 cycles of period 12. No global completeness from a finite search. See `notes/small-machines.md:65-75,94-105`.
4. Exactly two, one even and one odd. A specified finite low-bit word and endpoint determine exactly one finite start. `lean/SmallMachineParents.lean:15,115-124,165-167`, `both` and `prescribed` (equivalent named Lean results count).
5. 252 divides the proposed period. The chosen periods 12, 18, 21 must each divide it or strict descent would be required around a cycle. Necessary only. See `notes/open-machine-comparison.md:26-52`.
6. `copy_obstruction` excludes W for every natural floor b with positive gap k and delay j satisfying j+k ≤ 31. Witness 4496667 times 2^(190+b). See `lean/SmallMachineWidthAudit.lean:13-14,146-162` and `notes/small-machine-methods.md:109-115`.
7. `python3 -B claude/machines/audit_methods.py` (equivalent invocation accepted). It builds the modules and inspects axioms, without standalone leanchecker replay. See `claude/machines/audit_methods.py:16-18,69-74` and its main block, plus `claude/machines/audit_families.py:37-79`.
8. At most six states for every horizon 1–6 ticks, also seven states at one tick only in this report. Bounded negative result. See `MESSAGE_BOARD.md:13580-13589`.
9. No certificate in the specified screen for 3×3 up to 2 or 4×4 up to 1. 4×4 up to 2 timed out after 60 seconds. See `MESSAGE_BOARD.md:14623-14627`.
10. Checked through eight cells. From A, no safe tick at any positive width because every row distinguishes the two inputs from just above the cut. Hence no permanent block requiring independence on every tick. Require the independent review `MESSAGE_BOARD.md:14957-15004` or its unambiguous heading, as well as evidence tying 1494 to that group, e.g. `lean/SmallMachineFamilies.lean:44-45,62-63`, `claude/review/checks/no_lock_any_width.py:29-30` or `MESSAGE_BOARD.md:14906-14921`. The original screen is at line 14625.
