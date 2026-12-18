# Exact-arithmetic experiments

A family certified by an affine identity applies to all lifts covered by that identity. A scan over a finite range checks that range.

## A full adder and programmable Boolean gates

[CollatzGates.py](CollatzGates.py) uses the ordinary shortcut map, including on the cycle through 1. Each input has a fixed low program and the data bits immediately above it. The clock runs for a fixed number of ticks. The program search uses the desired truth table only when choosing the program.

```sh
python3 -B experiments/CollatzGates.py
python3 -B experiments/CollatzGates.py 1110
python3 -B experiments/CollatzGates.py 00010111
```

The first command checks all 16 two-input and 256 three-input functions and prints a full adder. Give four or eight output bits in increasing input order to find a program. The examples request NAND and majority. Use the same program width even when the program starts with zeros.

| Operation | Seed with data $z$ | Ticks | Read |
|---|---|---:|---|
| NAND | $64z+33$ | 11 | Lowest bit |
| Three-input majority | $4096z+236$ | 22 | Lowest bit |
| Three-input XOR | $4096z+188$ | 22 | Lowest bit |
| Full adder | $8192z+7919$ | 24 | Lowest two bits |

For the full adder set $z=4a+2b+c$ where $a,b,c$ are single bits and $c$ is the incoming carry. The result modulo four is $a+b+c$. For instance, input `101` gives seed 48879 and final value 4646, ending in `10`. The outgoing carry is 1 and the sum bit is 0. These are finite checks. They leave open whether an output can feed another gate on the same orbit without repacking.

The Wolfram Language version returns `{0, 1, 1, 2, 1, 2, 2, 3}` for the eight inputs.

```wolfram
step[n_] := If[EvenQ[n], n/2, (3 n + 1)/2]
adder[z_] := Mod[Nest[step, 7919 + 8192 z, 24], 4]
Table[adder[z], {z, 0, 7}]
```

**Why the input width matters.** For input `010`, the seed 24303 reaches 20789 after 24 ticks, ending in `01`. Setting the very next high bit adds 65536 to the seed and leaves the three input bits and the program unchanged. Now 89839 reaches 2846, ending in `10`. The carry changes. This rules out placing arbitrary additional data directly above this particular adder while expecting its two output bits to stay unchanged.

## Second-block census

[CollatzSecondBlock.cpp](CollatzSecondBlock.cpp) counts ordered collisions after $k$ post-crest shortcuts and measures the following $k$ parities. The [saved CSV](CollatzSecondBlock.csv) covers both families through $k=28$. The `hard` rows sample the sparse family's parameter $n$. The `aligned` count includes the diagonal and counts collisions that are exact meetings. The `middle_energy` column measures collisions of the middle $k$ bits of $3^r$ before applying the shortcut map.

```sh
clang++ -O3 -std=c++17 CollatzSecondBlock.cpp -o /tmp/second-block
/tmp/second-block 1 28
```

The histogram uses 512 MiB at $k=28$. Use `1 15` for a quick check. [CollatzSecondBlockCheck.wls](CollatzSecondBlockCheck.wls) independently verifies every column through $k=12$ using the full exponents, modular powers and individual shortcut steps.

## Wolfram Language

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

## Python and data

The Python scripts use the standard library. For example, `python3 -B experiments/CollatzParityWords.py 2 -1` constructs a merger word for the pair $(x,9x-1)$.

| File | Contents |
| --- | --- |
| [CollatzParityWords.py](CollatzParityWords.py) | Constructs a dyadic refinement and two merging parity words for a pair of the form $(x,3^d x+c)$, optionally preserving a prescribed prefix. |
| [CollatzBalancedRecord.py](CollatzBalancedRecord.py) | Scans the odd states made by cutting low bits from powers of three and appending a one. Reproduce [the table](CollatzBalancedRecord.csv) with `python3 -B experiments/CollatzBalancedRecord.py --limit 4095 --jobs 4`. The scan includes candidate histories that cannot occur at the proposed starting exponent. |
| [CollatzTiltedFamily.py](CollatzTiltedFamily.py) | Scans the first $2^{20}$ parameters with `python3 -B experiments/CollatzTiltedFamily.py --bits 20` and compares the observed short-prefix counts to exact parity-word counts. |
| [CollatzTiltedSparse.py](CollatzTiltedSparse.py) | Run `python3 -B experiments/CollatzTiltedSparse.py` to verify the two three-bit families. Add `--weight 2 --family ones --audit-all` to replay every node of the two-bit certificate one step at a time. |
| [CollatzCrestClocks.py](CollatzCrestClocks.py) | Reproduces the clock bounds and longest common parity words, checks the logarithmic inequalities using rational arithmetic, and scans the 55% criterion. Run `python3 -B experiments/CollatzCrestClocks.py --budget-limit 10000` for the full range in the note. |
| [CollatzMersenneShadowSearch.py](CollatzMersenneShadowSearch.py) | Searches for modular mergers, secondary continuations, and nested or expanding return patterns after a rational reference prefix. Run it without arguments for its usage. |
| [CollatzMersenneShellSearch.py](CollatzMersenneShellSearch.py) | Lifts exact valuation classes, checks finite absorption bounds, and replays a fixed gap-two example. An optional integer argument sets a finite odd-exponent verification limit. |
| [CollatzOrderChecks.py](CollatzOrderChecks.py) | Computes exact rational recurrence orders with integer arithmetic, checks the first-entry formula and tests delayed failures of the Boolean constraint. |
| [CollatzGrowthChecks.py](CollatzGrowthChecks.py) | Checks the weighted and shifted identities on both machines, certifies Hankel ranks for seed 27 modulo 1009 and constructs all 4,096 words of 12 aligned gap pairs. |
| [CollatzPairChecks.py](CollatzPairChecks.py) | Checks all carry triangles through 11 pairs, reproduces the three-comparison bound and computes the least inputs for 21, 30 and 40 pairs in two ways. |
| [CollatzColumnBalance.py](CollatzColumnBalance.py) | Searches every pair, triple, and quadruple of distinct starts in a recorded aligned-pair word and verifies each strongest bound against the integer orbit. |
| [CollatzColumnBalanceSearch.py](CollatzColumnBalanceSearch.py) | Uses lattice reduction and integer optimization to discover nonnegative window weights. Requires NumPy, SciPy, and SymPy. |
| [CollatzColumnBalanceBreadth.py](CollatzColumnBalanceBreadth.py) | Counts how many distinct words satisfy the weighted tests and checks the scope of the resulting bounds. Requires SymPy. |
| [CollatzNearbyChecks.py](CollatzNearbyChecks.py) | Run `python3 -B experiments/CollatzNearbyChecks.py` to reproduce both million-input scans and the first six predicted five-cycles. |
| [CollatzRefinementCertificates.csv](CollatzRefinementCertificates.csv) | Saved table of 810 refinement certificates with parameters, source and target values, parity words, and affine offsets. |
