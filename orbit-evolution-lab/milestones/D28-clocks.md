# D2.8 · What can a clock tell us about an orbit?

**OEL recovered both benchmark functions on all positive inputs.** It found trailing-zero parity on 315 and binary width modulo three on 1494. It also recovered a shifted width clock on the related machine 18015. None of the six other open representatives admitted a reader of at most four states under either test.

[Wolfram notebook](../wolfram/D28Clocks.nb) · [Frozen protocol and prior work](https://github.com/smangano/numlogic/blob/b2c9820/orbit-evolution-lab/milestones/D28-protocol.md) · [All 100 cases](../examples/d2/d28-clocks.json) · [Lean laws and obstructions](../examples/d2/D28Clocks.lean) · [Lean interpretation](../examples/d2/D28Meaning.lean)

## The question

Given only a scanner's six rows, build a second machine that reads the binary digits of $x$ from low to high. It starts in state zero each time. Each final state has a label called the phase. For a clock of modulus $g$, the labels run from $0$ to $g-1$. On every eligible edge we require

$$c(F(x))=(c(x)+1)\bmod g.$$

If the scanner returns to its starting value after $n$ eligible steps, then $g$ divides $n$. The converse fails. A clock can keep ticking while the values grow forever. For example, the map $x\mapsto x+1$ has a parity clock.

[Claude proposed](https://github.com/smangano/numlogic/commit/fbca504) replacing the choice of a comparison interval from short samples in [D2.7](D27-discovery.md) with a verifiable phase. We supplied the clock equation and enumerated readers. No archived formula, ranking, sample period or cycle entered synthesis. Reference functions were used after synthesis to distinguish recovering a clock from merely matching its modulus. This experiment tests exhaustive discovery in a supplied language. It does not compare evolutionary policies.

## How much do the negative answers exclude?

**Positive** tests every edge from $x>0$, even a step into zero. **Moving** tests every edge with $F(x)\ne x$, even a step from zero. A positive fixed point defeats Positive. Moving exempts it, but still tests every step of a nontrivial cycle.

| Scanner | Positive | Moving |
|---|---|---|
| 315, solved control | Mod 2, four states | Mod 2, four states |
| 1494, open control | Mod 3, three states | Mod 3, three states |
| 14031 | Only mod 3 could work, needs ≥5 states | Impossible |
| 1611 | Only mod 2 could work, needs ≥5 states | Only mod 2 could work, needs ≥5 states |
| 11286 | Impossible | Impossible |
| 20358 | Impossible | Only mod 2 could work, needs ≥5 states |
| 23643 | Impossible | Impossible |
| 28724 | Impossible | Impossible |
| 18015, projects to 1494 | Mod 3, four states | Mod 3, four states |
| 28707, projects to 1611 | Impossible | Only mod 2 could work, needs ≥5 states |

**Impossible** excludes every function and every modulus $g\ge2$, regardless of memory. **Needs ≥5** is conditional. We have no existence proof for a larger reader in those cells. Sizes on successful cells are minima for deterministic low-first readers with a label on each state. The [census](../../lean/SmallMachine14247Census.lean#L17-L31) treats the last two codes as projections for the escape question. We tested their clocks directly.

The run tested moduli 2 through 6. We can also exclude every larger modulus **without extending the search**. The [checked cycle witnesses](../examples/d2/D28Clocks.lean) force the modulus to divide 1, 2 or 3 in every row and scope. For example, on 11286 the moving cycles through 8 and 23 have lengths four and nine. Their only common divisor is one. On 1611 the two-cycle through 2 leaves just modulus two. Across the 100 cases this gives six successful readers, 89 exclusions by cycles, and five exclusions limited by memory.

## Three clocks to inspect

**315.** On $68\to102\to153$ the numbers of trailing zeros are 2, 1 and 0. The phases are 0, 1 and 0. While it reads zeros the reader switches between two states. The first one locks in the answer, requiring two more states. The [older sign proof](../lean/OELPriceAgreement.lean) assigns a separate sign to zero. Here zero has phase 0 and the step from zero is exempt.

**1494.** The cycle $11\to28\to58\to11$ has widths 4, 5, 6 and 4. Its phases are 1, 2, 0 and 1. The [known width rule](../../lean/SmallMachine1494Top.lean#L66-L69) gives changes of $+1$ or $-2$, the same change modulo three. On $3\to0\to0$ the first step advances from phase 2 to 0. Neither scope requires the second step to advance.

**18015.** The selected clock gives 0 to zero and $(\operatorname{width}(x)+1)\bmod3$ to positive inputs. This interpretation came after the run. The [shared scanner proof](../experiments/groupings-sixth/ScannerStarts.lean#L18-L44) already gives the same two possible changes for inputs of width at least two. At width two, both 2 and 3 go to 7, so no such input lands at zero. The exceptional step $1\to0$ explains the offset. Width alone would give $1\to0$, whereas the shifted clock gives the required $2\to0$. This follows from known structure and does not resolve a new escape question.

## The most informative miss

In the notebook, select **14031** at **g = 3** and switch between the two scopes.

- Under Moving, $0\to1\to0$ forces $g$ to divide 2. The cycle $23\to57\to116\to23$ forces it to divide 3. No nontrivial clock can meet both demands.
- Under Positive, the step from zero is exempt, so the first argument disappears. The second leaves $g=3$. The steps $1\to0$ and $2\to0$ force equal phases for 1 and 2, ruling out a constant shift of width. Just nine inputs suffice to refute **every** reader through four states. In **Evidence** follow the survivors on 1, 2, 3, 4, 5, 7, 8, 10 and 12.

This is a concrete difference between the three starting states of the same scanner. It also explains why a clock alone cannot settle the difficulty of an orbit. A small cycle can preclude the clock even when the behavior of the remaining inputs is unknown.

## What was verified

1. The [synthesizer](../oel/d28clock.py) tries 1, 12, 216 and 5,248 reachable transition structures at sizes one through four, following the [earlier canonical enumeration](../oel/rank_search.py). It simultaneously reads an input and its image. It discards the first emission and remembers the output reader's state at the latest one, so padding cannot change the final phase. Each reachable ending gives an equation between two labels. Propagating differences along both directions solves all equations, even for composite moduli.
2. The [Lean checker](../lean/OELClock.lean) proves by induction that each closed table checks every eligible input to the actual scanner. It also proves return-time divisibility and the obstruction furnished by a closed walk, for **arbitrary** label functions. [The generated file](../examples/d2/D28Clocks.lean) contains the readers, reachable states and actual cycles. [A separate proof](../examples/d2/D28Meaning.lean) identifies all three formulas and equates the readers across scopes. The search does not import these interpretations.
3. The [independent Python check](../oel/d28verify.py) enumerates all $4^8=65{,}536$ labelled transition tables at four states for each bounded miss, retaining all assignments of output labels up to rotation in a bit mask. Smaller readers can be extended by unused states. It checks the lower bounds on successful readers similarly, one state below the reported minimum. The notebook repeats the finite exclusions using canonical enumeration. These finite exclusions and the search counts are computational results outside Lean.
4. The lists of inputs are sufficient witnesses, with no minimality claim. Earlier seeds sometimes allow several assignments. If a later equation joins two components, a formerly satisfied edge can fail. The generator revisits those edges. All original witnesses survived a full rerun.

## Replay

From `orbit-evolution-lab` with Python 3 and the repository's Lean toolchain, run

```sh
python3 -B -S d2.py clocks --check examples/d2/d28-clocks.json --replay
python3 -B -S -m unittest discover -s tests -p 'test_d28.py' -v
WolframKernel -noinit -noprompt -script wolfram/D28ClocksTest.wls
```

The first command regenerates the comparison, checks the independent evidence and replays the kernel proofs with an axiom audit. Omit `--replay` for the Python checks alone. Use `python3 -B -S d2.py clocks` to write the full report to standard output. Replace `--replay` with `--lean` to verify and print the generated Lean module. The [notebook](../wolfram/D28Clocks.nb) runs offline from the checkout. Choose **Evaluation → Evaluate Notebook**.

**Decision.** Stop at the [agreed ceiling](D28-protocol.md). The test found both known mechanisms and a related instance. The five bounded misses are the only cells where extra memory could change the answer. No claim about convergence follows.
