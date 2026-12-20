# M09 · Test whether feedback improves discovery

[Roadmap](../ROADMAP.md) · Conditional on an M08 go decision

**Closed by M08.** This brief preserves the original proposal. The separate [discovery-based redesign](../DISCOVERY.md#review-of-the-six-examples) stopped after review, before M09a.

**Question.** With the same checking budget, does selecting examples on which predictors confidently agree help us find more independently confirmed changes in unseen families?

Implement only the approved protocol. Freeze the candidate pools first. Use the same initial labels, features and learner settings for three selection policies. Check a random sample, cases of greatest disagreement, or cases of strong shared confidence in either direction. Include random exploration in the latter two. Audit every selection against the independent target. An example becomes a confirmed mistake only after that check.

Begin with an interpretable tree, a random forest and a gradient-boosted tree model such as XGBoost if justified by the protocol. Pin optional dependencies separately. Keep the deterministic driver usable without them.

## Acceptance

- [ ] Record family splits and verify that descendants, reversed pairs and duplicates stay on the same side. Test with deliberately leaked examples.
- [ ] Compare to random ranking, the frozen starting panel and simple observers under the same access rules. Report larger probes and source-aware alternatives separately.
- [ ] Report confirmed discoveries in a fixed shortlist, uncertainty by family and run, all costs and losses, and the number of mistaken high and low predictions. Keep the original top-20 measure only if M08 supports it.
- [ ] Apply the prespecified stopping rule. Repeat any apparent gain on untouched families. Document the outcome even if there is no improvement.

**Decision.** Without a replicated advantage, close this comparison and keep the examples. Any extension to evolving the generator needs fresh independent review.
