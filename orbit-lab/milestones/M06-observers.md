# M06 · Measure what an observer can see

[Roadmap](../ROADMAP.md) · Requires [M05](M05-baseline.md) · Can run alongside M07

**User story.** I want to compare scoring rules fairly and see how much information each used.

Build an observer interface that accepts a blind case identifier, authorized starts and the resulting numerical histories. Implement three separately labeled access levels.

| Access | Permitted inputs | Example baseline |
|---|---|---|
| Small orbits | Sampled starts below the small cutoff, with their full states | Difference in maximum first descent time |
| Larger probes | Explicit additional starts with their own budget | The historical 24 structured starts |
| Source available | Original expression and edit | Folded-constant check from Claude’s follow-up |

Provide a random ranking control. For the historical examples, export per-rule summaries of descent times, peak bit length, repeats, merging and sensitivity to flipping one input bit. Define denominators, sampling, tie breaking and treatment of unfinished traces. Report counts of rules, seeds, ticks and exact label checks separately. Use the same eligible pool for comparisons.

## Acceptance

- [ ] Remove identifiers carrying lineage, labels or edit details from blind inputs. Changing hidden fields while holding the transcripts fixed leaves scores unchanged. A request outside the allowed budget fails visibly.
- [ ] The three-shift controls are indistinguishable to small observers below 8 and separable using 8. Keep large intermediate states visible even when starts are small.
- [ ] Reproduce the 59 hits and two false positives with the larger probe policy. Show the list of seeds actually charged. Never describe those numbers as small-only prediction.
- [ ] Produce a report with score definitions, costs, random reference and results by rule family. Include one hand-checkable example per metric.
- [ ] Plot the stored summaries in the notebook. Select a point to inspect its permitted trace. Restrict label and lineage displays to the separate post-evaluation view.

**Stop here.** These are measurements on known examples. New cluster or prediction studies need the review in M08.
