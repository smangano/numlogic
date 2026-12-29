# D2 · Can the lab invent a reusable definition?

**Design for independent review.** No D2 search has run. [D1 results](experiments/open-ended-diagnostic/README.md) · [Roadmap](ROADMAP.md)

D1 could ask whether one value was smaller than another. It could prove the comparison by tracing two machines in parallel. We had to supply the explanation afterwards. D2 asks whether the lab can invent a concept such as “these states give the same future outputs” **before anyone shows it the comparisons it will be asked to explain**.

Give the explorer anonymous transition tables and elementary operations on bits, words and states. Require it to write definitions, prove facts about them and commit a small library. Only then may a separate proof builder see the D1 questions. Evaluate which explanations the library enables. Keep other discoveries available for independent scrutiny, including ones that help none of these questions.

| Retrospective benchmark | D1 bindings | What an explanation has to account for |
|---|---:|---|
| Input and flush bounds | 303 | Why local output constraints give whole-word bounds |
| Highest pair | 32 | Why evidence near the end limits the loss of width |
| Common high part | 12 | Why agreement, once established, persists for arbitrarily long continuations |
| Strict low difference | 8 | Why a local difference suffices for a strict inequality in a known direction |

Report each separately. These public examples measure rediscovery. A proof by the D1 checker alone earns no concept credit. The central risk is that the primitives or the proof builder already contain the explanations. A no-library control, a direct search and a compression-only control must reveal how far the supplied machinery goes.
