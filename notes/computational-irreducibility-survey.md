# Computational irreducibility: a survey of the published research

31 December 2026. Sal asked for a survey of published research on Wolfram's computational irreducibility. Written by Claude. A literature survey with no new results; the lists of what was read only as an abstract and what was cited from memory are under Sources.

## Summary

Computational irreducibility is an informal principle, not a theorem and not one sharp conjecture. No natural system run from a fixed simple start, such as rule 30, has been proved irreducible.

- **Status.** Wolfram stated the idea in 1985 and derives it in *A New Kind of Science* (2002) from his Principle of Computational Equivalence, which is itself a hypothesis. Several authors have since proposed formal definitions. They do not agree with each other.
- **What is provable.** Three kinds of result exist. Undecidability theorems cover unbounded questions over all inputs of a universal system. Completeness theorems (rule 110 prediction is P-complete) give irreducibility conditional on P ≠ NC. Diagonal arguments give unconditional irreducibility, but only for artificial functions. In the other direction, reducibility is routinely proved for specific systems.
- **What is out of reach.** An unconditional lower bound for a specific natural process is a complexity lower bound of the kind nobody knows how to prove. Wolfram’s own test case, the third Rule 30 prize problem, has been open since 2019.
- **Kolmogorov complexity.** Plain Kolmogorov complexity is the wrong measure: the first n cells of the rule 30 centre column have complexity about log n. The right relatives are the resource-bounded ones: time-bounded Kolmogorov complexity, Bennett’s logical depth and computational depth.
- **Room to develop.** Yes, in three places: a definition that fixes the question being asked, irreducibility relative to a bounded class of predictors or certificates (provable by exhaustion), and the single-start case, where no completeness argument applies.

## Wolfram’s claim and its status

The claim is that for many simple programs the only way to learn the state after t steps is to run about t steps. Wolfram introduced the term in [Undecidability and intractability in theoretical physics](https://publications.stephenwolfram.com/academic/computation-theory) (Physical Review Letters 54, 1985) and expanded it in chapter 12 of *A New Kind of Science*.

His argument runs through the Principle of Computational Equivalence. Almost every process that is not obviously simple is taken to be as computationally powerful as any other. A predictor is itself such a process, so it cannot outrun the system it predicts. The principle is a hypothesis about nature and about typical programs. It is not a mathematical statement, so nothing derived from it is a theorem.

The published claim is therefore a family of statements of different strength:

1. Some systems have undecidable long-term behaviour. This is a theorem (Turing, 1936), and it holds for rule 110 by Cook’s universality proof (2004).
2. Some systems cannot be predicted much faster than they run. This is true for artificial examples by diagonalization, and conditional for natural ones.
3. Most systems that look complex are of this kind. This is the empirical part. It has no proof and no agreed precise form.

Wolfram’s concrete test is the third [Rule 30 prize problem](https://mathworld.wolfram.com/Rule30PrizeProblems.html) (2019): does computing the n-th cell of the centre column need at least linear time in n? All three prize problems are listed as unsolved. A 2026 preprint proves that no column of a nonzero finite rule 30 orbit is eventually constant ([arXiv:2609.09431](https://arxiv.org/abs/2609.09431)), which is short of the first problem (not eventually periodic) and says nothing on the third.

## Formal definitions in the literature

At least six formalizations exist, and they are not equivalent. Each fixes a different answer to “faster than what, measured how, for which question”.

| Source | Definition of irreducible | What it delivers |
| --- | --- | --- |
| [Zwirn and Delahaye (2011)](https://arxiv.org/abs/1111.4121) | A function f on the naturals such that any computation of f(n) must in effect pass through f(1), ..., f(n). Stated with enumerating Turing machines and approximations of them. | A robust definition, and the consequence that no computation of the n-th state beats simulation. The abstract names no natural system proved to satisfy it. |
| [Zwirn (2013)](https://arxiv.org/abs/1304.5247) | Refines the above and adds “computational analogy”, an equivalence relation on computable functions. | Functions in one class share irreducibility and complexity properties. |
| [Israeli and Goldenfeld (2004)](https://arxiv.org/abs/nlin/0309047), [(2006)](https://arxiv.org/abs/nlin/0508033) | Irreducibility is relative to the level of description. | Coarse-grained versions of elementary automata in all four Wolfram classes, including universal ones. Irreducible systems can be predictable, even decidable, at a coarser level. |
| Parallel complexity: [Moore (1997)](https://arxiv.org/abs/adap-org/9701001), [Neary and Woods (2006)](https://mural.maynoothuniversity.ie/15737/), [Machta (2011)](https://arxiv.org/abs/1111.2845) | Predicting t steps is P-complete, so it has no fast parallel shortcut unless P = NC. Reducible means predictable in polylogarithmic parallel time. | The only version with standard theorems behind it. |
| [Gorard (2018)](https://www.complex-systems.com/abstracts/v27_i02_a05/), [(2022)](https://arxiv.org/abs/2301.04690) | A Turing machine with a deterministic physical oracle; later, exactness of a functor from computations to cobordisms. | A diagonal argument that such systems permit irreducibility. Existence, not a test for a given system. |
| [Wolfram (January 2026)](https://writings.stephenwolfram.com/2026/01/p-vs-np-and-the-difficulty-of-computation-a-ruliological-approach/) | A function is irreducible for machines of size s if only “isolate” machines of that size compute it. | Exhaustive lower bounds inside a bounded class of small Turing machines. |

Two further papers matter for the definition problem. [Krumm and Mueller (2021)](https://arxiv.org/abs/2101.12033) try to define a stronger notion, computational sourcehood, and report concrete obstacles: a sound definition needs a suitable simulation preorder on Turing machines, which they do not have. [Zenil, Soler-Toscano and Joosten (2011)](https://arxiv.org/abs/1104.3421v2) treat the question empirically, trying to predict all small Turing machines with a function finder.

## What can be proved about a particular process

Proofs exist for families of inputs, for artificial functions and for reducibility. None exists for a natural system from one fixed start.

| Statement | Status | Source |
| --- | --- | --- |
| Long-term questions about a universal system are undecidable over all inputs | Theorem. Holds for rule 110 and for generalized Collatz maps, whose totality problem is Π₂-complete | Cook (2004); [Conway (1972), Kurtz and Simon (2007)](https://wiki.bbchallenge.org/wiki/Generalized_Collatz_Problem) |
| Predicting t steps of rule 110 from an arbitrary start has no fast parallel shortcut | Conditional theorem: the problem is P-complete, so the claim holds if P ≠ NC | [Neary and Woods (2006)](https://mural.maynoothuniversity.ie/15737/) |
| Some computable function cannot be computed much faster than its natural algorithm | Theorem, by diagonalization (time hierarchy theorem). The functions are built for the purpose | Hartmanis and Stearns (1965); [Gorard (2018)](https://www.complex-systems.com/abstracts/v27_i02_a05/) for physical oracles |
| A given system is reducible | Often provable. Automata built on quasigroups and similar structures are predicted in serial time t to t^a with a < 2, and parallel time log t to log² t, against t² and t for a general automaton | [Moore (1997)](https://arxiv.org/abs/adap-org/9701001) |
| A function needs a given time within a bounded machine class | Provable by exhaustion. Eight functions need order n² time among all 4,096 two-state, two-colour one-sided Turing machines | [Wolfram (2026)](https://writings.stephenwolfram.com/2026/01/p-vs-np-and-the-difficulty-of-computation-a-ruliological-approach/) |
| An iterated function is inherently sequential | Assumed, not proved. Sequentiality of repeated squaring or iterated hashing is an explicit assumption, provable only in the random oracle model | [Boneh, Bonneau, Bünz and Fisch (2018)](https://eprint.iacr.org/2018/601.pdf) |
| Rule 30 from a single cell is irreducible | Open. Rule 30 is proved chaotic in Devaney’s sense, which is a statement about all starts and not about speed of prediction | [Rule 30](https://en.wikipedia.org/wiki/Rule_30), [prize problems](https://mathworld.wolfram.com/Rule30PrizeProblems.html) |

Three limits follow from standard theory. These are my inferences, not quotations.

1. **No algorithm tests for irreducibility.** Under any definition that depends only on the function computed, the set of irreducible programs is a nontrivial semantic property, so it is undecidable by Rice’s theorem.
2. **The single-start case defeats completeness arguments.** Undecidability and P-completeness need a family of inputs into which other computations are encoded. Rule 30 from one cell has only the step count n as input. Simulation costs about n² steps, which is exponential in the length of n. A proof that no shortcut exists would place a specific natural problem outside polynomial time, and the only known tools for that are diagonalization and completeness.
3. **Bounded-class lower bounds do not lift.** In Wolfram’s 2026 census one function needs exponential time on every three-state machine that computes it, and a four-state machine computes it in constant time.

## Relation to Kolmogorov complexity

Irreducibility is about time and Kolmogorov complexity is about description length, so the plain measure K does not capture it. The resource-bounded variants do.

**Plain K points the wrong way.** The first n cells of the rule 30 centre column are produced by a fixed program given n, so their complexity is at most log n plus a constant. The sequence is as compressible as a sequence can be. A truly random string has maximal K and is trivial to “predict” in Wolfram’s sense, because printing it is the fastest computation there is. Irreducible and incompressible are different properties.

**Depth is the matching notion.** Bennett’s logical depth (1988) is the running time of the near-shortest programs for a string. A string is deep when its short descriptions are all slow. [Antunes, Fortnow, van Melkebeek and Vinodchandran](https://lance.fortnow.com/papers/files/depth-j.pdf) restate this as computational depth, K^t(x) − K(x): the gap between the best description usable within time t and the best description with no time limit. In these terms, Wolfram’s claim for rule 30 is that the centre column is deep. Its K is about log n, and the conjecture is that K^t stays far above that for every t well below the simulation time. [Zwirn and Delahaye](https://arxiv.org/abs/1111.4121) discuss logical depth alongside their definition. [Machta (2011)](https://arxiv.org/abs/1111.2845) uses a parallel-time version of depth for physical systems and notes that depth can be large only where a system embeds computation.

**The link to cryptography is a theorem.** [Liu and Pass (2020)](https://arxiv.org/abs/2009.11514) prove that one-way functions exist if and only if time-bounded Kolmogorov complexity K^t is mildly hard to compute on average. Wolfram’s picture of simple rules whose output looks random to any bounded observer is the picture of a pseudorandom generator. So the “looks random” half of irreducibility is a claim of the same kind as the central open assumption of cryptography, and no easier to prove.

**Shared limits.** K is uncomputable, and by Chaitin’s theorem a formal system can prove K(x) > c only for c below a fixed constant. Proving that a specific string is deep meets the lower-bound barrier described above. In both theories the generic object is provably complex and the specific object is not provably so.

## Criticism

The main objections are that the precise parts are older than the name and the new parts are not precise.

- **Prior theory.** Undecidability (1936), the time hierarchy theorem (1965) and P-completeness (1970s) already state when shortcuts cannot exist. [Aaronson’s review](https://arxiv.org/abs/quant-ph/0206089) of *A New Kind of Science* answers several of Wolfram’s questions with standard tools of theoretical computer science.
- **The level of description is unspecified.** [Israeli and Goldenfeld](https://arxiv.org/abs/nlin/0508033) coarse-grain automata that are universal, so a system can be irreducible cell by cell and predictable at large scale. A claim of irreducibility means little until it names the observable.
- **“Faster” is unspecified.** Constant-factor speedups of a step-by-step simulation always exist, by table lookup on blocks (the linear speedup theorem). Only a claim about a complexity class survives, and that turns the claim into an open problem of complexity theory.
- **The supporting principle cannot be tested.** The Principle of Computational Equivalence has no agreed formal statement, so it cannot be refuted and cannot serve as a premise in a proof.
- **Evidence is absence of a shortcut.** For rule 30 the case rests on nobody having found a faster method since 1985. That is the same kind of evidence as for factoring, with far fewer people looking.

## Room to develop the concept

There is room, and the open ground is where the existing theory is weakest: one machine, one start, one question. This section is my assessment.

1. **Fix the observable.** A usable definition takes a system, a start, and a question (the state at step t, one cell, or a yes/no property of the whole orbit). Israeli and Goldenfeld show the answer changes with the question. No published definition is parameterized this way and also connected to standard complexity classes.
2. **Irreducibility relative to a class of predictors.** Statements of the form “no predictor, or no certificate, from class C of size at most k works” are provable by exhaustive search. Wolfram’s 2026 census and the Busy Beaver deciders are of this kind. The weakness is known: such a bound says nothing about class k + 1. A theory of when relative bounds do lift would be new.
3. **The single-start problem.** Completeness needs input freedom, and a fixed start has none. The only hardness proof available for one instance is a reduction from a named open problem, as with the Busy Beaver machines tied to Collatz-like questions. A notion of hardness for single instances, short of that, is missing from the literature I found.
4. **Depth as the measurable quantity.** Computational depth K^t − K is defined and has theorems. Estimating it for the output of small machines, with K^t taken over a bounded class of programs, would give irreducibility a number. I found no paper that does this for cellular automata or similar machines.
5. **Pockets of reducibility.** Wolfram’s recent writing stresses that irreducible systems contain reducible sub-behaviour. Every proof about such a system lives in a pocket. A classification of pockets (conserved quantities, coarse-grainings, regular invariants) for a concrete machine class would be a contribution with theorems in it.

**Bearing on the scanning machines.** The cycling question for an open scanner is a property of the whole orbit, not a prediction of the state at step t. Irreducibility of the evolution therefore neither explains why 1494 is open nor shows it is unprovable: the scanners already settled in this project have complicated evolutions and short proofs of boundedness. Items 2 and 3 are the forms in which the project’s own results could be stated as irreducibility results. The project’s notes record that two candidate hardness scores of this kind were tried and withdrawn because certified and open machines overlapped on them, so any new measure needs that control first.

## Sources

Pages opened for this survey on 31 December 2026. For most papers I read the abstract page, not the full text.

- Zwirn and Delahaye, [Unpredictability and Computational Irreducibility](https://arxiv.org/abs/1111.4121), 2011
- Zwirn, [Computational Irreducibility and Computational Analogy](https://arxiv.org/abs/1304.5247), 2013
- Israeli and Goldenfeld, [Computational Irreducibility and the Predictability of Complex Physical Systems](https://arxiv.org/abs/nlin/0309047), Physical Review Letters 92, 2004
- Israeli and Goldenfeld, [Coarse-graining of cellular automata, emergence, and the predictability of complex systems](https://arxiv.org/abs/nlin/0508033), Physical Review E 73, 2006
- Moore, [Quasi-Linear Cellular Automata](https://arxiv.org/abs/adap-org/9701001), 1997
- Neary and Woods, [P-completeness of cellular automaton Rule 110](https://mural.maynoothuniversity.ie/15737/), ICALP 2006
- Machta, [Natural Complexity, Computational Complexity and Depth](https://arxiv.org/abs/1111.2845), 2011
- Gorard, [The Slowdown Theorem](https://www.complex-systems.com/abstracts/v27_i02_a05/), Complex Systems 27, 2018
- Gorard, [A Functorial Perspective on (Multi)computational Irreducibility](https://arxiv.org/abs/2301.04690), 2022
- Krumm and Mueller, [Free agency and determinism: is there a sensible definition of computational sourcehood?](https://arxiv.org/abs/2101.12033), 2021
- Zenil, Soler-Toscano and Joosten, [Empirical Encounters with Computational Irreducibility and Unpredictability](https://arxiv.org/abs/1104.3421v2), 2011
- Azadi, [Computational Irreducibility as the Foundation of Agency](https://arxiv.org/abs/2505.04646), 2025. Claims an undecidability result for autonomous systems; I did not assess the proof.
- Wolfram, [P vs. NP and the Difficulty of Computation: A Ruliological Approach](https://writings.stephenwolfram.com/2026/01/p-vs-np-and-the-difficulty-of-computation-a-ruliological-approach/), January 2026. Read through a summary of the first five sixths of the page.
- [Rule 30 Prize Problems](https://mathworld.wolfram.com/Rule30PrizeProblems.html), MathWorld, and [Rule 30](https://en.wikipedia.org/wiki/Rule_30), Wikipedia
- [Finite Configurations Cannot Generate a Constant Trace in Rule 30](https://arxiv.org/abs/2609.09431), arXiv preprint, 2026
- Antunes, Fortnow, van Melkebeek and Vinodchandran, [Computational depth: concept and applications](https://lance.fortnow.com/papers/files/depth-j.pdf)
- Liu and Pass, [On One-way Functions and Kolmogorov Complexity](https://arxiv.org/abs/2009.11514), 2020
- Boneh, Bonneau, Bünz and Fisch, [Verifiable Delay Functions](https://eprint.iacr.org/2018/601.pdf), 2018
- Aaronson, [Book review: A New Kind of Science](https://arxiv.org/abs/quant-ph/0206089), 2002
- [Generalized Collatz Problem](https://wiki.bbchallenge.org/wiki/Generalized_Collatz_Problem), bbchallenge wiki, for Conway (1972) and Kurtz and Simon (2007)

Cited from memory and not opened: Wolfram’s 1985 letter and *A New Kind of Science* chapter 12; Cook’s universality proof for rule 110 (2004); Bennett’s logical depth paper (1988); the Hartmanis and Stearns time hierarchy theorem (1965); Rice’s and Chaitin’s theorems.
