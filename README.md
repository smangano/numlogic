# numlogic

Research on the binary structure of Collatz iteration. The Mathematica notebooks develop Boolean formulas for fixed-width transitions and explore what happens when another input bit is added. The Lean modules formalize parity lifting, finite descent and merger certificates, and obstructions to bounded merger searches. The Wolfram Language and Python scripts reproduce exact-arithmetic experiments.

The formal work uses the shortcut map $T(n)=n/2$ on even inputs and $T(n)=(3n+1)/2$ on odd inputs. One shortcut step combines an ordinary odd step with its forced division by two. Some notebooks use other clocks or compress longer runs of even steps, so check the local map before comparing stopping times. The Collatz conjecture remains open. Notebook titles containing “proof” refer to exploratory arguments, conjectures, or claims at particular widths.

## Main results

- A fixed parity word gives an exact affine map on a binary residue class. Adding another input bit splits the class into two classes with opposite next parities. [Affine lifting](CollatzDescent.lean)
- For the Mersenne start $2^r-1$, the first $r$ shortcut steps reach $3^r-1$. In the family $r=1+2\cdot3^M$, explicit progressions of $M$ realize prescribed numbers of shrinking returns before a merger with a shorter Mersenne start. [Merger progressions](CollatzMersenneHardRealization.lean)
- If $3^r\equiv-37\pmod{2^H}$ and $3^r>4^H$, the post-crest orbit of $2^r-1$ avoids the post-crest orbit of every shorter Mersenne start at all pairs of clocks at most $H$. For each $H$, arbitrarily large even $M$ in the same family satisfy these conditions. [Bounded merger obstruction](CollatzMersenneRationalShadow.lean)
- After leaving a negative-cycle prefix, the original orbit can take an arbitrarily long halving run at a fixed first-shadow depth. The extra odd steps required for an equal-slope merger can increase during this run. Exact experiments construct later mergers on selected refinements. [Second delay proof](CollatzMersenneShadowExit.lean) · [Refinement experiments](CollatzMersenneAfterShadowExperiments.wls)
- In the normalized pair $(729u-1,729u-10)$, each finite odd-tail prefix can occur for some actual hard-family parameter. The full collection of odd $u$ is a larger domain. Convergence of its second coordinate is equivalent to the full Collatz conjecture. [Tail test](CollatzShadowTailTest.lean)
- A $5m$-bit input range has at most $27^m+29^m$ distinct images after $5m$ shortcuts. This bounds how long a nonrepeating orbit can stay in that width. It can exit upward. [Width bounds](CollatzWidthGrowth.lean)

## Mathematica notebooks

Open the `.nb` files in Mathematica. They are working notebooks with saved inputs, outputs, and exploratory notes. [CollatzConsise.nb](CollatzConsise.nb) is a starting point for the Boolean generator. [CollatzJacobsthalNumbers.nb](CollatzJacobsthalNumbers.nb) develops the bucket-index calculations. The two MUnit notebooks load `CollatzBinary/CollatzBinary.m` from a separate checkout.

| Notebook | Contents |
| --- | --- |
| [BoolProb.nb](BoolProb.nb) | Explores Boolean normal forms, expression size, and probability estimates for high-bit predicates. The product rule used in the estimates assumes independence. |
| [BooleanAdder.nb](BooleanAdder.nb) | Prototypes Boolean full-adder formulas and vector addition with explicit carries. Some examples call an external `symbolic2Matrix` helper. |
| [BooleanLogicAndCollatz.nb](BooleanLogicAndCollatz.nb) | Journal-article scaffold with a project abstract on width-by-width Boolean Collatz formulas and placeholder sections on Collatz and circuits. |
| [ColatzTes.nb](ColatzTes.nb) | MUnit tests comparing the seven-bit Boolean transition with numerical Collatz evaluation. |
| [ColatzTest.nb](ColatzTest.nb) | MUnit tests for the Boolean generator at five, nine, and twelve bits. A saved five-bit comparison differs at input 25. |
| [Collatz.nb](Collatz.nb) | Generates numerical trajectories and minimizes truth tables to obtain bit-transition formulas for small widths. |
| [CollatzConsise.nb](CollatzConsise.nb) | Builds and iterates the Boolean Collatz generator. Includes formula-construction tools, high-bit experiments, and cycle questions. |
| [CollatzCycles.nb](CollatzCycles.nb) | Iterates Boolean formulas at fixed widths and inspects the resulting expressions and cross terms in a cycle investigation. |
| [CollatzData.nb](CollatzData.nb) | Collects sample trajectories and counts or groups their lengths and binary-digit behavior. |
| [CollatzFinal.nb](CollatzFinal.nb) | Develops symbolic rules for the highest three output bits and checks their width-by-width recurrence. |
| [CollatzJacobsthalNumbers-scratch.nb](CollatzJacobsthalNumbers-scratch.nb) | Scratch calculations for classifying bucket transitions and indexing their inverse or related sequences. |
| [CollatzJacobsthalNumbers.nb](CollatzJacobsthalNumbers.nb) | Defines bit-width buckets and their transition indices. Studies the three cases, their Jacobsthal boundary formulas, and example bucket graphs. |
| [CollatzLogic.nb](CollatzLogic.nb) | Tabulates Boolean transition formulas for successive input and output widths up to eleven and twelve bits. |
| [CollatzLogicGenerator.nb](CollatzLogicGenerator.nb) | Implements a recursive generator for low and high output-bit formulas across input widths. |
| [CollatzPatterns.nb](CollatzPatterns.nb) | Looks for recurring high-bit terms and for the way new variables enter Boolean formulas when the width increases. |
| [CollatzProofs.nb](CollatzProofs.nb) | Works through finite-width transition arguments for two to five input bits and follows cases that reach larger widths. |
| [Fermat.nb](Fermat.nb) | Standalone symbolic scratch notebook expanding binary-digit expressions for sums of squares and higher powers. |
| [ProofOfCollatz.nb](ProofOfCollatz.nb) | Develops candidate inductive formulas for the high output bits and examines Boolean exclusions and cross terms. |
| [ProvingCollatzRecurrence.nb](ProvingCollatzRecurrence.nb) | Models Collatz transitions with a vector full adder and a right shift to compare numerical and symbolic recurrence formulas. |
| [ProvingCollatzRecurrence2.nb](ProvingCollatzRecurrence2.nb) | Continues the full-adder and shift approach with alternate carry and Boolean normalization formulas. |
| [bcolatzScratch.nb](bcolatzScratch.nb) | Scratch implementation of a Collatz bit generator with large-width and formula-size experiments and an incomplete base-three follow-on. |
| [collatz3Proof.nb](collatz3Proof.nb) | Tests symbolic Boolean substitutions and minimization in a small-width Collatz derivation. |
| [proof1forcollatz.nb](proof1forcollatz.nb) | Gives an elementary argument that the binary representation of $3n+1$ for positive odd $n$ contains at least two zero bits. |
| [scratchBoolean.nb](scratchBoolean.nb) | Empty Mathematica scratch notebook. |
| [volumecurves.nb](volumecurves.nb) | Standalone notebook defining and plotting normalized Monday and Tuesday volume curves. |

## Lean modules

| File | Contents |
| --- | --- |
| [CollatzDescent.lean](CollatzDescent.lean) | Defines the shortcut map, parity counts, and affine lifting. Proves the parity-word bijection and gives reusable descent certificates. |
| [CollatzRunDescent.lean](CollatzRunDescent.lean) | Evaluates all-odd runs from $2^rq-1$ and subsequent halving runs. Tracks odd counts and proves bucket-drop bounds. |
| [CollatzBucketBounds.lean](CollatzBucketBounds.lean) | Relates convergence to per-width descent bounds. Checks small buckets and constructs delayed first drops. |
| [CollatzCoalescence.lean](CollatzCoalescence.lean) | Gives exact mergers for neighboring or related inputs and transfers convergence through a common future. |
| [CollatzCoefficient.lean](CollatzCoefficient.lean) | Gives the affine carry formula, bounds runs of expanding parity blocks, and compares inverse costs after a common future. |
| [CollatzDigitEnvelope.lean](CollatzDigitEnvelope.lean) | Proves the sharp bound $T^k(a)+1\leq 3^s$ for $a<2^k$ with $s$ odd steps. Develops quotient bounds and width-extension cutoffs. |
| [CollatzWidthGrowth.lean](CollatzWidthGrowth.lean) | Counts parity weights and bounds the image of the $5m$-bit range. Derives width escape and polynomial-growth repetition bounds. |
| [CollatzOddMersenneBasics.lean](CollatzOddMersenneBasics.lean) | Proves exact early steps for odd-exponent Mersenne starts and a smaller-ancestor construction for exponents congruent to $5$ modulo $6$. |
| [CollatzMersenneGapTwo.lean](CollatzMersenneGapTwo.lean) | Joins an odd Mersenne exponent and its successor two steps after their respective crests, with equal total odd counts. |
| [CollatzMersenneObstacle.lean](CollatzMersenneObstacle.lean) | Proves early extremality for odd-exponent Mersenne starts and lower bounds on odd steps needed by a smaller source to join them. |
| [CollatzMersenneRigidity.lean](CollatzMersenneRigidity.lean) | Separates affine slopes and offsets in bounded post-crest windows. Shows when a collision forces equal suffix clocks and lifts to other exponent classes. |
| [CollatzMersenneMerges.lean](CollatzMersenneMerges.lean) | Verifies explicit exponent progressions with exact Mersenne mergers and proves a fixed-gap-two horizon obstruction. |
| [CollatzMersenneAncestors.lean](CollatzMersenneAncestors.lean) | Lifts reverse parity words to obtain smaller ancestors. Certifies ancestor families and excludes smaller ancestors on specified classes. |
| [CollatzMersenneHard.lean](CollatzMersenneHard.lean) | Proves contracting returns and mergers for adjacent pairs and pairs of the form $(x,9x-1)$. Applies them to hard-family crests. |
| [CollatzMersenneHardLift.lean](CollatzMersenneHardLift.lean) | Connects the low bits of the normalized crest to the parameter $M$. Proves bit lifting, periodicity, and negative reference congruences. |
| [CollatzMersenneHardRealization.lean](CollatzMersenneHardRealization.lean) | Constructs whole parameter progressions that realize a prescribed number of hard-family returns followed by a merger. |
| [CollatzMersenneShadow.lean](CollatzMersenneShadow.lean) | Uses the negative fixed point and a negative cycle to separate the pair $(z,9z-1)$ within independent clock bounds. |
| [CollatzMersenneRationalShadow.lean](CollatzMersenneRationalShadow.lean) | Transfers separation of signed rational orbits to positive crests. Proves the bounded-window obstruction for every smaller Mersenne exponent. |
| [CollatzMersenneShadowExitEntry.lean](CollatzMersenneShadowExitEntry.lean) | Evaluates both endpoints and odd counts after a prescribed number of three-step negative-cycle blocks. |
| [CollatzMersenneAfterShadowRigidity.lean](CollatzMersenneAfterShadowRigidity.lean) | Gives a scale condition under which collisions of $(3^dA-1,A-10)$ force equal clocks and the exact difference in odd counts. |
| [CollatzMersenneShadowExit.lean](CollatzMersenneShadowExit.lean) | Realizes a second, exact halving delay in the hard family and verifies the ensuing odd-count deficit and merger obstruction. |
| [CollatzMersenneShells.lean](CollatzMersenneShells.lean) | Gives reusable merger formulas for specific valuations of $r+1$, including odd and even quotient cases. |
| [CollatzMersenneSecondary.lean](CollatzMersenneSecondary.lean) | Develops secondary merger certificates in deep valuation classes, including the class where $r+1$ has valuation 54. |
| [CollatzParityWords.lean](CollatzParityWords.lean) | Verifies explicit parity words for contracting returns, expanding returns, exits, and merger obstructions, including opposite terminal phases. |
| [CollatzRewriteBarrier.lean](CollatzRewriteBarrier.lean) | Proves obstructions with bounded odd-step budgets and checks ascent rewrites that certify smaller sources in specified classes. |
| [CollatzShadowTailTest.lean](CollatzShadowTailTest.lean) | Checks an opposite-phase witness, proves convergence equivalence for one unrestricted tail family, and verifies prefix realization and a ternary constraint for actual parameters. |

### Check the Lean proofs

Use Lean 4.29.0 and its bundled `Std` library. From the repository root, compile in dependency order into a temporary directory.

```sh
(
  set -e
  build_dir=$(mktemp -d)
  trap 'rm -rf -- "$build_dir"' EXIT
  export LEAN_PATH="$build_dir"

  for module in \
    CollatzDescent CollatzRunDescent CollatzBucketBounds CollatzCoalescence \
    CollatzCoefficient CollatzDigitEnvelope CollatzOddMersenneBasics \
    CollatzMersenneGapTwo CollatzMersenneObstacle CollatzMersenneRigidity \
    CollatzMersenneAfterShadowRigidity CollatzMersenneMerges CollatzMersenneHard \
    CollatzMersenneHardLift CollatzMersenneHardRealization CollatzMersenneAncestors \
    CollatzParityWords CollatzRewriteBarrier CollatzMersenneShadow \
    CollatzMersenneShadowExitEntry CollatzMersenneShadowExit \
    CollatzMersenneRationalShadow CollatzMersenneSecondary CollatzMersenneShells \
    CollatzShadowTailTest CollatzWidthGrowth
  do
    lean -o "$build_dir/$module.olean" "$module.lean"
  done
)
```

## Exact-arithmetic experiments

A family certified by an affine identity applies to all lifts covered by that identity. A scan over a finite range checks that range.

### Wolfram Language

Run scripts from the repository root with `WolframKernel -noinit -noprompt -script FILE.wls`. On macOS, if the kernel is absent from your path, use `/Applications/Wolfram.app/Contents/MacOS/WolframKernel`.

| File | Contents |
| --- | --- |
| [CollatzDescentExperiments.wls](CollatzDescentExperiments.wls) | Checks bit-bucket first drops subject to a step cap and refines affine descent certificates by parity. Accepts bounds such as `--bucket-max=8 --parity-depth=8` for a small run. |
| [CollatzSurvivorExperiments.wls](CollatzSurvivorExperiments.wls) | Counts survivors of fixed-width descent tests and constructs inverse examples with delayed first drops. |
| [CollatzMersenneExperiments.wls](CollatzMersenneExperiments.wls) | Searches exact exponent residues for synchronized mergers and scans a wider finite range of Mersenne exponent pairs. |
| [CollatzRewriteExperiments.wls](CollatzRewriteExperiments.wls) | Checks ternary lifts and smaller-source rewrites during the initial Mersenne ascent. |
| [CollatzMersenneTightening.wls](CollatzMersenneTightening.wls) | Audits merger coverage, bounded collision rigidity, reverse-word ancestors, and refined return and exit certificates in deep valuation classes. |
| [CollatzMersenneShadowExperiments.wls](CollatzMersenneShadowExperiments.wls) | Tests rational reference orbits and searches exact merger certificates in exponent valuation classes. |
| [CollatzMersenneHardFamilyExperiments.wls](CollatzMersenneHardFamilyExperiments.wls) | Lifts prescribed shrinking returns to parameter progressions and verifies the affine mergers and inverse costs. |
| [CollatzMersenneAfterShadowExperiments.wls](CollatzMersenneAfterShadowExperiments.wls) | Constructs and audits selected exits after a negative-cycle prefix, including a second halving delay. Loads and runs the hard-family audit first. |

### Python and data

The Python scripts use the standard library. For example, `python3 -B CollatzParityWords.py 2 -1` constructs a merger word for the pair $(x,9x-1)$.

| File | Contents |
| --- | --- |
| [CollatzParityWords.py](CollatzParityWords.py) | Constructs a dyadic refinement and two merging parity words for a pair of the form $(x,3^d x+c)$, optionally preserving a prescribed prefix. |
| [CollatzMersenneShadowSearch.py](CollatzMersenneShadowSearch.py) | Searches for modular mergers, secondary continuations, and nested or expanding return patterns after a rational reference prefix. Run it without arguments for its usage. |
| [CollatzMersenneShellSearch.py](CollatzMersenneShellSearch.py) | Lifts exact valuation classes, checks finite absorption bounds, and replays a fixed gap-two example. An optional integer argument sets a finite odd-exponent verification limit. |
| [CollatzRefinementCertificates.csv](CollatzRefinementCertificates.csv) | Saved table of 810 refinement certificates with parameters, source and target values, parity words, and affine offsets. |
