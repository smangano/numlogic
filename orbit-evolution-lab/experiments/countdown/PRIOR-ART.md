# What the five-state countdown already gives away

[Diagnostic and scope](README.md) · [D2 source review](../../D2-PRIOR-ART.md) · [Repository index](../../../PRIOR_ART.md)

The target here is the known width deadline for the [five-state table](../../../lean/CountdownFive.lean#L70-L88). The research question concerns how much of its derivation a program could generate. We already knew the answer when designing the screen.

## The direct solution

[Yamalidou, Moody, Lemmon and Antsaklis, *Control of Petri Nets Based on Place Invariants*, `2.1, p. 17, equations (3)–(4)](https://academicweb.nd.edu/~lemmon/publications/1996/place-invariant-automatica.pdf#page=3) describe how a vector in the integer left kernel of a net's incidence matrix gives a conserved weighted sum. See also the [Catalyst.jl implementation](https://github.com/SciML/Catalyst.jl/blob/1c2c047a061b1b81b68c101ae9315db84dc69941/src/network_analysis.jl#L919-L928).

Use five places for scanner states and two for digits. A row $(q,b)\to(r,e)$ consumes a state token and an input digit and produces the next state and an output digit. Count unread and emitted digits together. Every ordered scan including its flush is a firing sequence. The reverse implication is unnecessary. The ten columns give

$$
H(q)+g(b)=H(r)+g(e).
$$

Normalize $H(0)=0$. Subtracting a common constant from digit weights preserves these row equations. In a sum unchanged by adding a high zero we already need $g(0)=0$. That leaves **only the weight of a one**. The one-bit input and a nonnegative integer measurement satisfying the width and expiry bounds force $g(1)=1$.

| Row used | Consequence |
|---|---|
| $(0,1)\to(1,0)$ | $H(1)=1$ |
| $(1,0)\to(2,0)$ | $H(2)=1$ |
| $(1,1)\to(3,0)$ | $H(3)=2$ |
| $(3,0)\to(4,0)$ | $H(4)=2$ |

Substitution checks the other six rows. After seeing a one the scanner never returns to state 0. Two final zeros take every such state to state 2. The first emission is zero, so dropping it and trimming high zeros do not affect the sum. Adding the row equations now gives an exact loss of one on every positive input. Zero stays zero. This is the reasoning behind the archived [balance and tick lemmas](../../../lean/CountdownFive.lean#L85-L145). A direct linear-equation solver gets the state values once we supply the type of invariant. The boundary checks still matter.

## Nearest methods

* **Choosing a recursive statistic.** [Katsura, Kobayashi, Sakayori and Sato, Example 3, p. 5](https://arxiv.org/pdf/2507.20726#page=5) give folds computing list length, sum and both together. [Theorem 1, `5.1, Example 7 and Remark 1, pp. 11–12](https://arxiv.org/pdf/2507.20726#page=11) show how a model of the abstract integer clauses gives a model of the original constrained Horn clauses and specify the linear templates. The first coefficient range already contains the list sum over integer digits. See the pinned Catalia [learner](https://github.com/hopv/catalia/blob/5ee6493e996863c8ec22c42d786822d6af39c7f6/src/absadt/learn.rs#L257-L301) and [structure maps](https://github.com/hopv/catalia/blob/5ee6493e996863c8ec22c42d786822d6af39c7f6/src/absadt/learn.rs#L483-L542). The scanner, canonicalization and clock obligations would first need a faithful clause encoding. We have not tested Catalia on that encoding. Expressibility gives no guarantee of synthesis.
* **Selecting an inductive relation.** [Garg, Löding, Madhusudan and Neider, ICE, `3](https://madhu.cs.illinois.edu/CAV14ice.pdf) learn from required examples, forbidden examples and implications. Here the examples are initial configurations, nonzero configurations at expiry and transitions of the pair (word, clock). Our tiny screen checks a fixed set of implications. An interactive teacher would have to search for violations beyond this set.
* **Checking a proposed sum.** [Filiot, Gentilini and Raskin, `3.1, Lemma 3.2, Algorithm 1 and Theorem 3.5, pp. 9–11](https://lmcs.episciences.org/1590/pdf#page=9) decide functionality of a group-weighted automaton in quadratic time by checking consistent delays. For a fixed additive digit weight with $g(0)=0$, one branch returns the input sum less the retained output sum including the flush. A second returns 1 on a nonempty canonical input and 0 on the empty word. Both branches terminate on an end marker. Equality on every canonical word is functionality of their union over the additive group of integers. This checks an exact decrement, which is stronger than step closure alone. It presupposes a weight to test.

## The remaining distinction

For the *same marked representation*, the [Lean separation](../../../lean/CountdownSeparation.lean#L181-L185) rules out every finite-state inductive reader, even with constant slack, and exhibits a one-counter reader. Changing the input to a word and a separate clock and supplying an integer register already moves beyond the finite-state side. This diagnostic made those changes explicitly.

The known methods cover all the ingredients for a direct proof. A program that produces the measurement, intermediate facts and independently replayable induction would be a useful engineering calibration. Crediting it with inventing a proof method would also require evidence that the supplied rules had left that choice open. [The proposed stopping condition](README.md#decision-pending-independent-criticism) addresses this distinction. No novelty claim or performance comparison follows from the source check.
