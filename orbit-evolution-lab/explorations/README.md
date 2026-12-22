# Can a program find the missing proof step?

[Small diagnostic](composition.py) · [Checks](../tests/test_composition.py) · [Existing referee](../REFEREE.md) · [M13 results](../DISCOVERY.md)

**Exploratory branch only.** This four-case check automates one previously supplied proof dependency. It uses known public examples, with no population run, training, changes to the referee or new mathematical claim. The discovery and inheritance decisions remain unchanged.

## Result

A short program derived the partner scanner from the source rows and then assembled seven valid proof chains on three known examples. The direct method solved the same three. The chains give another route to established results. They add **zero solved machines** in this comparison.

| Given scanner | Derived partner | Link | Partner proofs | Composite proofs | Direct proofs |
|---:|---:|---|---:|---:|---:|
| 28922 | 321 | Checked, needs partner | 1 | 1 | 1 |
| 13377 | 10257 | Checked, needs partner | 4 | 4 | 4 |
| 13173 | 25803 | Checked, needs partner | 2 | 2 | 2 |
| 20918 | 31203 | Refuted at 1 | 10 | 0 | 0 |

Counts are accepted parameter settings. Several can prove the same fact. These are selected cases with known answers. The diagnostic compares coverage with a specified leaf language, without a matched CPU or work budget. It supplies no estimate of the prevalence of transfer.

From `orbit-evolution-lab/` run

~~~sh
python3 -B -m explorations.composition
python3 -B -m unittest discover -s tests -p test_composition.py -v
~~~

## A proof with a missing part

Let $D(x)=\lfloor x/2\rfloor$. To prove that every orbit of $F$ eventually repeats, try to find another scanner $G$ with

$$D(F(x))=G(D(x)) \quad \text{for every }x\ge 0.$$

If the projected orbit repeats then some projected value occurs infinitely often. There are only two possible original values above it. Two visits to the same projected value need not suffice, but three force a repeat.

**Finding the partner.** Even inputs force $G(y)=D(F(2y))$. In this scanner convention, $F$ drops the first emission. Start a copy of the scanner in the state reached after reading the first zero of $2y$, including the silent tail when $y=0$. Move that state to label zero by rotating labels and updating destinations consistently. The copy drops the next emission. This constructs the forced function on the even inputs. The all-input finite product must still check the relation, including odd inputs and the canonical zero tail. This is an application of the [existing low-bit deletion argument](../../lean/SmallMachineFactors.lean#L17-L105).

**Waiting for a proof.** The program first checks all links without any partner proofs. A successful edge is recorded as conditional. It then builds a bank of independently checkable partner packets in reverse order. Each open goal is keyed by its six transition rows. The original [M11 referee](../oel/driver.py#L113-L176) rechecks the full dependency chain. The diagnostic explicitly excludes self-links.

**Generating a partner proof.** For each scanner try delays 0 and 1 and periods 1 and 2. The first 16 settings use the four one-state bit maps as binary ranks. The other 16 use the longest zero or one run with a floor of 0 or 1. For the run argument, infer and check a bound once per marking and floor. Test the terminal return separately at each timing. Keep the bound when a particular return test fails. A successful combination must still pass M11 as a complete packet. The comparison on each original scanner uses the same 32 settings with the ordinary producer. Tests also verify that the factored route gives the same complete packets as the ordinary producer on the four partners.

For example, 28922 reduces to 321. The projected zero-run bound works with floor one. Delay zero and period two fail the return check at 86, where two steps give 254. The same bound works with delay one and period two. The full chain then settles 28922. The direct version also finds that setting on 28922.

**Rejecting a tempting error.** For 20918 we get $F(0)=1$ and $F(1)=2$. The even input forces $G(0)=0$. But $D(F(1))=1$ while $G(D(1))=0$. The machine actually [escapes from every seed](../../lean/SmallMachineSlow.lean#L143-L151). All ten successful partner proofs are irrelevant to this transfer. The tests also reject a mismatched target, an equal-tick alias without a bridging certificate, and a corrupted terminal table.

## Where the idea comes from

| Baseline | What it already provides | What this diagnostic adds or leaves open |
|---|---|---|
| Giesl, Schneider-Kamp and Thiemann, [AProVE 1.2, PDF pp. 2–3](https://imada.sdu.dk/u/petersk/papers/IJCAR06-aprove-tool.pdf#page=2) | Sound processors replace a dependency-pair termination problem by smaller obligations. Closing the proof tree establishes termination of the term rewriting system. | Here the goal is eventual repetition of integer orbits. Using proof steps with explicit outstanding premises is established practice. |
| Borralleras et al., [Algorithm 1 and Theorem 1, PDF pp. 6–7](https://www.cs.upc.edu/~erodri/webpage/papers/tacas17.pdf#page=6) | For a control-flow component, the procedure synthesizes conditional invariants and ranking functions. Returning conditions certifies conditional termination under those conditions. | A scanner projection here is a relation between two systems. Proving that relation alone cannot establish recurrence. |
| Johansson et al., [Hipster, PDF pp. 6 and 10](https://arxiv.org/pdf/1405.3426#page=6), [Isabelle implementation at 91f6ea3, lines 40–104](https://github.com/moajohansson/IsaHipster/blob/91f6ea3f1166a9de547722ece6445fe843ad89b4/HipsterExplore.ML#L40-L104) | Failed conjectures can be retried once new lemmas become available. Goal-directed exploration can stop when the goal closes. | This check matches the exact outstanding scanner dependency. It does not synthesize arbitrary lemmas or learn a tactic. |
| [Existing M11 controls](../run_controls.py#L46-L70), [independent subchecks](../background.py#L58-L77), [known equivalences](../../lean/SmallMachine17262.lean#L15-L46) | M11 already combines proofs, using a supplied target and partner in its control. The earlier census already supplies the reductions. | We derive the target directly from rows and join independently generated evidence. 25803 and [10257](../../lean/SmallMachine25902Factors.lean#L8-L18) compute the same tick functions as 17262 and 25902 respectively. |

I inspected these primary sources and the linked Hipster source. I did not rerun their benchmarks. The [earlier Orbit Evolution Lab survey](../../PRIOR_ART.md#orbit-evolution-lab) covers evolutionary tactics, lemma reuse and syntax-guided synthesis. This check establishes no originality.

## What should count as progress?

Keep three records apart.

1. **A checked fact.** Retain it even when it has no consumer. A conditional reduction may be true and useful later.
2. **A checked use.** Another proof incurred a specific obligation before this helper was offered. Substituting its evidence into that obligation and replaying the chain succeeded. Count the use once per independent consumer and obligation. A fragment match or a proof of a different scanner does not qualify.
3. **An additional capability.** Remove the helper, aliases and dependent cached results. Allow ordinary search to rebuild it within the same budget. Count a gain in coverage only if the baseline actually loses a solved task. Record cost savings separately.

On these examples the first two events occur. The direct baseline already solves all three positive tasks. Closing a dependency and improving the set of provable results are different achievements.

**Next question for review.** Can a bounded search learn *which proof operation to try* from unresolved obligations? Let the mutable object be a small typed program taking a goal to a list of subgoals and a reconstruction recipe. Start with direct checks, deletion of a bit and splitting a run proof into a contraction and a terminal condition. Only the existing checker may approve a reconstruction. Preserve checked facts with no immediate use. Compare against direct search **and** exhaustive composition of the same operations. Use unrelated solved examples, fixed budgets, explicit cycle rejection and a removal replay. If direct enumeration closes the same obligations at comparable cost, stop. The present diagnostic contains hand-written operations and no evolution. This branch stops before that experiment and before independent review.
