# D2.8 · Clock search fixed before the run

**Question.** Given the six scanner rows alone, can OEL label natural numbers with a finite-state clock that advances by one on each eligible tick? [Claude's review](https://github.com/smangano/numlogic/commit/fbca504) proposed a bounded search. Sal asked for both rediscoveries first and the rest of the open census second. This is exhaustive synthesis. No price, training population or hand-written phase enters the search.

## Domains matter

For $g=2,\ldots,6$ require

$$c(F(x))=(c(x)+1)\bmod g.$$

- **Positive** means $x>0$. The equation applies even if the next value is zero. A cycle through zero lacks a checked edge, so only cycles entirely in positive values must have length divisible by $g$.
- **Moving** means $F(x)\ne x$. Every nontrivial cycle is covered, including those passing through zero. This removes self-loops without excusing the transient edges leading into them. A fixed point of either sign cannot advance a clock at itself.

These scopes take account of [Claude's correction](https://github.com/smangano/numlogic/commit/f9e387b) while keeping the conditions local. In particular, $3\to0$ on 1494 poses no difficulty for positive inputs. Only the edge $0\to0$ conflicts with width modulo three. Conversely $0\to1\to0$ and a positive three-cycle on 14031 already exclude all nontrivial moduli on moving inputs. Test the actual scanner in each scope.

## Panel and success

1. Run 315, then 1494. Compare the smallest successful readers with the known clocks up to a constant rotation on **all positive canonical words**, and report zero separately. For 315 the [sign of the trailing-zero count](../lean/OELPriceAgreement.lean) flips at each positive tick. For 1494 the [width dichotomy](../../lean/SmallMachine1494Top.lean#L66-L69) gives $+1$ or $-2$, hence $+1$ modulo three. Success requires recovering the functions. Hitting the same modulus alone is weaker. Keep benchmark definitions outside the synthesizer.
2. Apply the unchanged search to [the remaining representatives](../../lean/SmallMachine14247Census.lean#L17-L31) 14031, 1611, 11286, 20358, 23643 and 28724. Also test 18015 and 28707 directly. The two reductions for escape do not establish clock equivalence.
3. Use the same deterministic order everywhere. Return one minimum reader per successful scope and modulus. Record how many reachable transition structures of each size admit at least one labelling. No inference of proof diversity from these counts. Use a generic Lean replay for the selected readers. Report separately what is checked by computation.

## Fixed search and end point

Read canonical bits from low to high, with the empty word for zero. Try every rooted reachable deterministic binary transition table on one to four states, up to renaming, using [M14's generator](../oel/rank_search.py). A state's output is its residue. Calculate the directed pairs of final states attained by input and image using a finite product. Remember the output state at the last emitted one, discard the scanner's first emission, and flush on zeros. Each pair forces a difference of one modulo $g$. Solve by propagating differences in both directions, choosing residue zero at the first state of each new connected component. This covers every labelling up to independent rotations. It does not require a prime modulus.

For a miss, look for an unrestricted obstruction in cycles found from starts 0 through 255 within 512 ticks, also checking the known 11286 cycle seeds 138 and 12000. A cycle can rule out a modulus only if **every** edge is eligible. Otherwise give finite inputs sufficient to reject all the tested structures and verify that obstruction independently. Neither a bounded miss nor the absence of an observed cycle rules out larger clocks. Stop after the panel. Do not increase the bound or try to prove convergence with the clock.

## What this builds on

- [Barceló, Figueira and Morvan, Theorem 4.4, pp. 9–10](https://drops.dagstuhl.de/storage/00lipics/lipics-vol272-mfcs2023/LIPIcs.MFCS.2023.17/LIPIcs.MFCS.2023.17.pdf#page=9) enumerate colored automata and test a product with an automatic relation. For two colors the edge condition here is proper coloring. For larger moduli we demand a specified successor. Their undecidability theorem concerns arbitrary automatic graphs with no state cap. It does not imply undecidability for this scanner class. [Khoussainov and Minnes, Theorem 7](https://pi.math.cornell.edu/~minnes/LCsurvey.pdf#page=14) also gives decidability for the check with any fixed reader.
- [Almeida, Moreira and Reis, Theorem 1, PDF p. 3](https://arxiv.org/pdf/0906.3853#page=3) give the canonical enumeration used here. Compare the [FAdo 2.1.4 generator](https://www.dcc.fc.up.pt/~rvr/FAdoDoc/_modules/FAdo/rndfap.html), which also uses canonical strings for sampling.
- [Olšák, §2.1](https://cl-informatik.uibk.ac.at/images/publications_pdf/2019/MO_IJAC20.pdf#page=4) relates signed lengths of walks to homomorphisms into directed cycles. Each transition structure here gives a finite graph of reader states. On that graph we seek exactly such a homomorphism.

The methods and both benchmark identities have precedents. The gap is which small readers work on the exact scanner panel and how much a failure excludes. This is an application and a check on OEL. A clock constrains returns and permits growth forever.
