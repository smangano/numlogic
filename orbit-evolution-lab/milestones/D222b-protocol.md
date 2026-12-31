# D2.22b · Does a failed proof tell us what to remember?

**Decision before the run.** Go for [Claude’s proposed comparison](https://github.com/smangano/numlogic/commit/547a3fea) on the public [D2.22a](D222-protocol.md) remainder. Stop after one pass and the conditional controls below. No model calls, evolution, population generation, reserve access or budget spend. These are solved examples. Success measures the construction of a replacement proof.

## Freeze the tasks

Take the [30 pinned tables](../examples/d2/d222/tasks.json) in order. Remove every direct, window or enumeration hit in [the original run](../examples/d2/d222/report.json) and every additional success in [the independent review](../examples/d2/d222/review.json). Check the resulting list before running.

| Family under renaming, ignoring reset | Codes |
|---|---|
| 031422 | 315, 28706 |
| 031530 | 5022, 17169, 28935 |
| 034015 | 13814, 40338 |
| 035015 | 13815, 40374 |
| 034115 | 13820, 40554 |
| 035011 | 14247 |

Only the six rows are search inputs. Report both tables and families. A hit on **315** is a warm-up only. Earlier work already has a five-state price for it. Large prices known on 13815 and 40374 exceed this checker's limit. The 12 are the remainder of specific searches, not a list of open problems.

## Common test

Read the canonical binary word low bit first, including the empty word for zero. Try strides 1 then 2 on each reachable reader of at most 24 states. Require a positive charge per transition, a nonnegative final fee, and nonincrease at the chosen stride for **all** natural inputs. The maximum price on the first one or two values bounds the width at every tick.

For each stride first seek an exact failure certificate on inputs 0 through 63. Weight the changes in transition counts and final indicators by nonnegative integers. If **all** totals are nonnegative and the total width change is positive, every allowed price fails. Use a single row when possible, then the D2.22a integer elimination. Otherwise solve the full live product with rational linear inequalities for charges and prefix bounds. Scale positive solutions to integers, subject to the existing checker limit of a billion. A solver timeout (two seconds per call or the remaining budget) or an unrepresentable price is unresolved. No charge box of eight as in the old small-reader control. A negative solver result without a finite witness gets no split guidance. Only the common product check followed by an independent Lean ceiling and repetition proof counts. A broken finite witness alone earns zero.

## Matched comparison

One local wall clock allowance of **20 seconds per method per table**, rotating method order by table, up to six tables in parallel. Include proposal generation, samples, solving and Python verification. Exclude process startup, loading the fixed tasks and final Lean replay. Stop each method at the first verified price, exhaustion of its specified proposals, or timeout. Ignore late answers. Record checked reader counts, states, elapsed time, unresolved comparisons and examples of refinement. Counts at timeout are machine dependent.

* **Guided.** Start with the reachable scanner. Clone one state, independently redirect incoming edges (including either copy of a self-loop), preserve reset, require all states reachable and identify renamings. The child projects onto its parent. Score each child by how many of the parent's two stride witnesses now have a negative coordinate, then by the sum of the largest such deficits per witness divided by its weight mass. Break ties with a fixed pseudorandom stream. Keep the best 12 distinct children per level. Allow neutral steps. Try all masks through eight incoming choices, otherwise sample 256 masks per state. A split can preserve a past obstruction while preparing a later split.
* **Random.** Same generator and beam width, random priority alone. Both use seed 222, restarted per arm and table. One trajectory each, so no estimate of win probabilities.
* **Ordered.** All reachable rooted binary memories in the repository's canonical size order, starting at one state. No requirement to project to the scanner.
* **Suffix.** Scanner times the last k digits read, with initial zeros, k starting at one. Remove unreachable pairs and stop at the first product over the state cap. Forgetting the oldest digit maps the next product onto the previous one.

For any guided-only ceiling rerun all three controls from scratch with **200 seconds each**. Only a non-warm-up ceiling that survives this comparison qualifies for further study. Report reverse wins. Do not tune, retry a miss, or initiate evolution. Check any lead against the earlier language and record its family. A timeout cannot establish a state lower bound. The random and guided arms can miss even a reader that projects to the scanner.

## Why this test

[Hofbauer, WST 2013, §§3–4, pp. 2–3](https://www.imn.htwk-leipzig.de/~waldmann/WST2013/papers/paper_10.pdf#page=2) repairs overweight right paths by adding weighted left paths in a possibly nondeterministic automaton for rewriting. Completion may diverge. [Azzopardi et al., Propositions 1–2, Theorem 4 and §7](https://arxiv.org/pdf/2307.09776#page=10) refine abstractions from counterexamples to strategies, including fairness refinements. The finite-arena termination result does not bound the memory of a price on all words. [Filiot et al., Theorem 4.3](https://arxiv.org/pdf/1111.0862#page=15) handles inclusion for a fixed deterministic right-hand sum automaton. [Our previous fitter](https://github.com/smangano/numlogic/blob/58fc1760/orbit-evolution-lab/oel/d213fit.py#L35-L88) already searches charges for a fixed graph. These ingredients leave a small empirical question. Does selecting a deterministic state split using the failing **weighted counts** produce a checked ceiling the direct controls miss? This is a comparison of applications of known ideas, with no claim of originality.
