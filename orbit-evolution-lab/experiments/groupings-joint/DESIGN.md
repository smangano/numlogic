# One common input for each joint transition

Decision before the run, 28 December 2026. [Claude's review](https://github.com/smangano/numlogic/blob/724f9c5/MESSAGE_BOARD.md#L24520)
supports one test, capped at one hour. Use the four public certificates
from [merged main](https://github.com/smangano/numlogic/tree/281974231a0e9c55a1db143a205bf646b9cb66ce)
in this order. The group labels are the zero-based ones in the proofs.

| Reader states | Groups | Source | Git blob |
| ---: | ---: | --- | --- |
| 14 | 8 | [Proof001](../groupings-reduction/verified/Proof001.lean) | f6726ccccab3ecb20b07748e20a71ba11177fa27 |
| 27 | 8 | [Proof000](../groupings-matched/verified/Proof000.lean) | 4c8909d84327b206fefb01dce9cf4cecce6528f2 |
| 29 | 13 | [Proof013](../groupings-expanded/verified/Proof013.lean) | b0d89cc16c08e9ba6863d65b9bc838c3a016fa07 |
| 42 | 14 | [Proof002](../groupings-matched/verified/Proof002.lean) | 74ff2ae747421bafa9a1d9dbd4a11be2ade75e8e |

Write $v(x)$ for the tuple of the four group labels on the same input
and $T$ for one tick of 1494. Admit the edge $v(x) \to v(T(x))$ with
gain $m=w(T(x))-w(x)$ for each natural number $x$, including zero.
Different edges can use different inputs. Requiring only agreement
on the move already permits the common cycle in [these tables](https://github.com/smangano/numlogic/blob/7928f4d/MESSAGE_BOARD.md#L24513).

The question is whether the joint graph still admits a cycle of mean
gain 1/4. The existing certificates give $4m-1 \le p(s)-p(t)$ for
every projected edge $s \to t$. On a cycle of mean 1/4 the sum of
the nonnegative slacks is zero for each reader. Keep only edges
attaining equality in all four readers. Any cycle left has mean 1/4.

## Procedure and stop

- Check concrete inputs in order of increasing width. Use a finite
  traversal of the low-bit prefixes to cover longer inputs if needed.
  An edge is accepted only with a common integer witness. Check for a
  return path as each new tight edge enters. Stop on the **first** cycle
  of any length. Verify its concrete transitions against the four Lean
  definitions and check the bound by projection.
- If the exact traversal finishes with no cycle, validate coverage of
  every input before reporting a strict improvement. Absence from a
  sample cannot establish one. Computing the exact improved rate
  would require further work on the full graph.
- One wall-clock hour maximum. No restart of the budget. Timeout,
  resource failure or unresolved coverage is inconclusive. No other
  readers, longer windows, or follow-up search after a cycle.
- Use only the four public tables and the scanner for this test.
  Keep all 91 historical patterns sealed, including membership checks
  and reconstruction. This manually selected combination is separate
  from the blind experiment and confers no release eligibility.

The joint groups are a common refinement of four partitions. See
[the existing baseline](../../../PRIOR_ART.md#evolving-groupings-on-1494)
and [Clarke et al., Lemma 4.10, pp. 772–773](https://www.cs.cmu.edu/~emc/papers/Papers%20In%20Refereed%20Journals/Counterexample-guided%20abstraction%20refinement.pdf#page=21)
for the stronger requirement of a common concrete path. This test
requires a witness for one edge at a time.
