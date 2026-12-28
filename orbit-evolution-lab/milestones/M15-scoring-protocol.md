# M15 score and scheduling comparison

**Go for the two changes requested by Sal.** [Claude’s first diagnostic](https://github.com/smangano/numlogic/blob/d67baa5/MESSAGE_BOARD.md#L23893) and [two proposed runs](https://github.com/smangano/numlogic/blob/d67baa5/MESSAGE_BOARD.md#L23947) concern the [original M15 settings](../protocol/m15.json). We know the theorem, the least prices and the failure of the original evolutionary score on these presentations. This measures sensitivity to the search policy within a supplied proof format.

## What varies

1. Repeat the unchanged `fresh_random` and `evolution` arms of the frozen trial.
2. **Prefix, eager.** Every program gets the original evaluation. For tournament selection use only 0 (no usable gain), 1 (sample gain), 2 (exact gain) or 3 (exact gain and motion). Use evidence available for that reader, even if a later sample test succeeds. Simply capping 4 and 5 at 3 would still reward success on samples.
3. **Prefix, lazy.** Apply the same prefix test on admission. Check the full program only the first time it wins a tournament. An edit draws two winners. Both are eligible, in draw order, even if the edit uses only one. Admit the newly generated child at this proposal number and charge any winning parent separately by its birth number. Skip ineligible proposals even if a helper appears later. A parent selected twice gets at most one full evaluation. Fresh draws have to earn selection too. No end-of-slot drain. This can skip a winning program. Measure both admissions and actual checks.

Retain the same grammar, replacement, 1/8 fresh probability, ancestry, pseudorandom streams, helper definitions and checker. The archive for each slot starts empty. Do not give the search any information from the saved solutions. The two prefix methods must produce identical admissions, parents and scores for the common prefix of each presentation. The two controls keep their original tapes.

## Measurement and stopping rule

Run presentations 0–7 on the Studio. Pause each slot on the first Lean proof, exhaustion, four million admissions or 114 CPU seconds, with the same 120-second hard budget including waited Lean children. Use isolated processes and at most 24 concurrent workers. Report eight slots per method, at most 3,840 CPU seconds in total. For every evolutionary success run a separate masked audit at the same limit, up to 24 additional slots. Keep those costs and outcomes separate.

Only a kernel proof of `M15.NoInfiniteRemovals` counts. Report wins, total CPU including misses, proofs per CPU time, matched attempts, submitted tables and the frequency of the previously identified comparison (`first.True.flat`). Distinguish a higher win count from lower cost. Random already reached 8/8. A tie on proofs with lower total CPU would be an efficiency improvement. Do not infer an advantage from proposals per second alone.

Check all trace digests, paired prefix streams, matched probes, timing and certificates. Replay winning programs after resolving aliases. Halt on a failed audit. Stop after these runs. Do not tune the score, add protected slots or move to other machines on these data. These presentations vary one known argument, so no population-level inference is intended.
