# Final comparison before opening the 1494 records

28 December 2026. Sal authorized a single evaluation and release after merging
PR 125. The [audit protocol, §5](../groupings-1494/PROTOCOL.md#5-the-independent-audit)
and [Claude's review](https://github.com/smangano/numlogic/blob/7188a9b/MESSAGE_BOARD.md#L24569)
precede this decision. The comparison uses material already on
[main at 30f545b](https://github.com/smangano/numlogic/tree/30f545b8b468f676944a17d072cf49cd1e4672da).
The historical cases are correlated and publicly documented. The blind part
is the separation of search and selection from the 91 answers.

## Frozen population

Use every registered grouping champion slot, including repeated readers.
No selection of the best reader for a particular historical case.

| Study | Caps | Methods | Slots | Distinct readers |
|---|---|---|---:|---:|
| [Pilot](../groupings-1494/FREEZE.md) | 16, 32, 64 | Uniform and directed once each, random, neutral and evolution on seeds 0–7 | 78 | 7 |
| [Expanded development](../groupings-expanded/DESIGN.md) | 64, 128, 256 | Same methods and seeds, plus structure on seeds 0–7 | 102 | 25 |

Four readers recur across the two studies. Keep the studies separate.
The expanded run reused the task. Its reporting caps are smaller than
the allowed search memory. Include the common move-only reader wherever
it won. Include neither losing archives nor the diagnostic 1,024-state band.

The [matched replication](../groupings-matched/DESIGN.md) selected hits
on one already identified word, even if a reader lost its cell. Neither
its hits nor its auxiliary best-so-far ledger entries are a registered
multi-band comparison for this benchmark. The targeted compression,
directed slope study and hand-picked joint graph are also outside this
population. No post-hoc combinations, new searches or tuning.

Before release the pilot had no improvement over the controls. In the
expanded run only structure seed 2 at 64 states qualified for review.
Its six-move exclusion and the unchanged best rate of 1/4 stand
independently of whether that word appears in this fixture.

## Integrity and decision rules

- [prepare.py](prepare.py) takes no fixture. It checks the 60 uncompressed
  ledger hashes, champion assignments, reader hashes and original proof
  replay status, including the [expanded recovery](../groupings-expanded/verified/resume.json).
  It reconstructs exact products and regenerates the Lean sources for all
  32 distinct submissions across studies. Each must agree byte for byte
  with the prior kernel-checked file. No substitution on failure.
- [frozen.json](frozen.json) contains the graph labels, edges, reader
  tables, slot identities and provenance. SHA-256 of the file is
  `767fdfc4c003cef5621508c3b5a4c7f0d258c21ee33809b73b9df4a6797d881c`.
  A separate custodian verified the pinned sources and the [pre-pilot
  digest](../groupings-1494/custody/SHA256). Use the original order,
  multiplicities and inclusive minimum starting widths.
- Evaluate in a separate directory with only the frozen data, the
  custodian's fixture and two evaluators. Each group emits its signed
  width change on departure. [audit.py](audit.py) propagates origin
  masks forward. [crosscheck.py](crosscheck.py) independently propagates
  viable vertices backward. Require exact set agreement.
- Read canonical words low bit first. Include zero only at floor zero.
  Before the final one, consume at least the required number of low bits.
  Arbitrary extensions are covered by finite reachability. Independently
  compute the maximum available prefix length for each state or show it
  is unbounded using reachable cycles. Require identical initial groups
  and check that all vertices occur without the floor. Restrict only the
  starting groups. No width condition is reimposed along the path.
- Report `all` for no abstract path from any group, `domain` for an
  additional exclusion only after the starting restriction, and `open`
  for a surviving abstract path even under the restriction. Such a path
  cannot establish that an actual orbit realizes it. Unsupported records,
  missing evidence or disagreement stop publication as unresolved.
- Commit the digest of the complete 16,380-row table before interpretation.
  Release all rows together. Retire this benchmark permanently from blind
  evaluation. Label subsequent analyses as post-release descriptions.
