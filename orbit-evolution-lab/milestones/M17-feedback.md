# M17 · Improve the training problems and fitness functions

[Roadmap](../ROADMAP.md) · Requires the [M16](M16-transfer.md) evaluation protocol and fresh groups · Branch `M17`

**Demonstration.** A scoring program confidently recommends a bad method. The lab saves the counterexample, proposes a new measurement and checks whether the next generation makes better use of its budget.

For [proof attempts](M15-13814.md#what-an-attempt-contains), a concrete choice is which unresolved case to study and what new quantity to measure. Track newly covered cases on predeclared obligations and downstream uses in replayed proofs. Rewarding the number of rules alone would favor duplicates and arbitrarily narrow restrictions. Keep promising unused rules in the archive independently of their current score.

## Deliverables

1. Begin with the fixed selection rule and archived failure cases. Compare simple trees using generator, circuit and orbit information with trees that can also inspect earlier proof attempts. Exclude later results and withheld evidence. Compare with a fixed schedule, random selection and directed search. Keep data collection, feature generation, fitting and search costs visible.
2. Search for new measurements and scoring programs on development groups. Combine useful features with earlier ones and refit. Test whether the evolved features add anything over the same learner under equal budgets. A checked training label can describe a particular proof procedure’s result. It cannot turn a timed-out search into a mathematical impossibility.
3. Separately test evolving new machines that expose mistakes. Keep easy and intermediate examples in the mix. Compare a fixed curriculum, recorded challenges replayed in order and live generation. Log which generator created each task.
4. Only combine changes that survived individual comparisons. Keep the independent verification rules, evidence ledger and hidden evaluation tasks outside the evolving populations.

## Acceptance

- [ ] A misleading scorer can win its training proxy while the report still exposes its failure on independently checked outcomes. No assessor can write its own credit.
- [ ] Score selection by verified yield under the full cost allowance. Show which ablation removes a gain. Use new confirmation groups after every revision informed by a previous evaluation.

**Decision.** Keep the simplest policy that delivers the measured capability. If feedback fails, preserve the programs and consider [M18](M18-campaign.md) only for an independently justified method.

**Optional Wolfram view.** Follow a mistake through the proposed feature, revised score, changed choice and proof outcome. Compare new methods against simple alternatives on the same cases.
