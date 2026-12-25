# Exact-arithmetic experiments

A family certified by an affine identity applies to all lifts covered by that identity. A scan over a finite range checks that range.

## Three-state integer recurrences

Run `python3 -B experiments/SmallMachineExitMemory.py` to replay the [one-pass exit test](../notes/exit-memory-controls.md) on five solved tables, shortcut Collatz and three controls through width 20. Add `--write` to regenerate the [per-cut counts](../results/small-machine-exit-memory.csv).

Run `python3 -B experiments/SmallMachine40338Windows.py` for the finite checks behind [the 40338 proof](../notes/40338-termination.md): both identities, the block, defect and barrier rules on $2^{14}$ quotients, the 128 window labels compared with Lean, the 24-state walk and a census of all seeds below $2^{16}$. Add `--write-table` to print the label lists.

Run `python3 -B experiments/SmallMachine13814Certificate.py` for the [matrix-to-counter calculation on 13814](../notes/13814-discovery.md). It replays the certificate and the example starting at 159485 and checks 49,152 phase and remainder pairs. Pass `--candidate FILE` to check the rewrite inequalities, all six strict V rules and high-zero padding for another JSON model. Use the solver’s `pad` option when generating it.

Run `python3 -B experiments/SmallMachine13814Windows.py` to check the first-block rank and witnesses, replay the calculation for [later blocks](../notes/13814-first-sync.md#later-blocks) and compare all 24,576 phase labels to the Lean file. Add `--write-ranks` to regenerate [the label table](../lean/SmallMachine13814Ranks.lean). The kernel checks each transition independently of the generator.

Run `python3 -B experiments/SmallMachine13814Sync.py` to regenerate the [12–16-bit summary](../results/13814-synchronization.json). Add `--csv DIR` to export the seeds, individual block removals and pre-entry snapshots. The [experiment report](../notes/13814-synchronization.md) explains the separate waits and the test for a decrease across three extensions.

Run `python3 -B experiments/SmallMachine13814Returns.py` for the [width-return comparison](../notes/13814-width-returns.md). It measures the next block or ending separately from the first width drop or ending, and replays a 68-bit remainder that takes 126 ticks to shrink.

Run `python3 -B experiments/SmallMachineRunScreen.py` to check the [joint run screen](../notes/small-machine-run-screen.md) on 15 representatives. It replays the finite orbit sample, verifies the repeated scan states behind the counterexamples and checks the four digit bounds for 315.

Run `python3 -B experiments/SmallMachineArithmetic.py` to derive all 24 integer recurrences and one-step output tests and check the [catalogue](../results/small-machine-arithmetic.json). Use `--write` to regenerate it. See the [equations and derivation](../notes/small-machine-arithmetic.md) and [Wolfram Language interface](../notebooks/SmallMachineArithmetic.wl).

## Machine 315

Run `python3 -B experiments/SmallMachine315Audit.py` for a clean Lean 4.29.0 build, kernel replay and axiom audit of the [complete cycle classification](../lean/SmallMachine315Classification.lean).

Run `python3 -B experiments/SmallMachine315Evidence.py` to check the finite graphs for the [cycle classification and conditional escape rate](../notes/315-independent.md) and replay the moving block examples.

## Machine 17169

[SmallMachine17169Prior.py](SmallMachine17169Prior.py) compares 21 numerical sequences and three positive controls against the term fields of a pinned OEIS export. See the [prior-art note](../notes/17169-prior-art.md#search-record-and-reproducibility) for commands and limitations.

## Weighted four-bit scores

Run `python3 -B experiments/SmallMachineWeightedExact.py` with Z3 on PATH for two opposite controls and all eight settings of 17169. Run `python3 -B claude/machines/audit_17169.py` for the [independent Lean proof](../notes/17169-weighted.md). The latter needs no solver.

## Orbit feedback

Run `python3 -B -m experiments.OrbitFeedbackAudit` from the repository root. [The audit](OrbitFeedbackAudit.py) replays [Claude's generator](../claude/review/checks/feedback_target_baselines.py) with seed 1219, checks the initial 128 pairs and reports which examples survive the larger probes and the 64-step deadline. [The decision and the doubling example](../notes/orbit-feedback-design.md#what-survived-the-checks) explain why the comparison stopped before training.

## Lattice cycles in every dimension

[LatticeLongExact.cpp](LatticeLongExact.cpp) is an independent exact check of both long-period C reports. It computes integer comparison thresholds from scratch, splits at depth 18, replays subsets and compares every depth total and representative. It also checks the 11 and 19 controls. Run from this directory with a C++17 compiler supporting 128-bit integers. Omit `-fopenmp` for a serial run.

~~~sh
g++ -O3 -std=c++17 -fopenmp LatticeLongExact.cpp -o /tmp/long-exact
OMP_NUM_THREADS=24 /tmp/long-exact 11 19 LatticeLongSearch-*.result
~~~

[LatticeAllDimensions.py](LatticeAllDimensions.py) checks every possible starting maximum at the chosen phase for the all-even fraction $24/65$. Each tree handles every dimension together. It replays each repeat and tests three known fractions. See the [proof and comparison with Claude's implementation](../notes/lattice-2465.md) and the [counts by maximum](LatticeAllDimensions.csv).

```sh
python3 -B experiments/LatticeAllDimensions.py --jobs 8 > /tmp/lattice-exact.csv
cmp experiments/LatticeAllDimensions.csv /tmp/lattice-exact.csv
```

[LatticeCycleCounts.py](LatticeCycleCounts.py) replays subsets of each repeat leaf to count reduced orbits of lengths 2, 5, 8 and 46. The [proof and sign diagnostic](../notes/lattice-2465.md#periods-and-counts-in-every-dimension) explain how these give dimension-dependent counts. Run `python3 -B experiments/LatticeCycleCounts.py --jobs 8` or use `--negative-only` for the 511 signed starts alone.

[LatticeShortCounts.py](LatticeShortCounts.py) reverses each possible word and replays the signed tuples to check the [additional counts](../notes/lattice-2465.md#four-additional-periods-checked-independently) for periods 1, 3, 11 and 19. Run `python3 -B experiments/LatticeShortCounts.py`. For 84 and 103 it computes only the magnitude bounds.

[LatticeLongBounds.py](LatticeLongBounds.py) restricts periods 84 and 103 to 53 and 65 active ticks. [LatticeLongPilot.py](LatticeLongPilot.py) exhausts possible coordinates for the six known planar words and samples a search tree. The [reduction and sampling limits](../notes/lattice-2465.md#reductions-at-periods-84-and-103) preceded the independent exhaustive searches. Run each with `python3 -B` from this directory.

[LatticeLongSearch.c](LatticeLongSearch.c) is the multithreaded exhaustive search for a fixed period and active count, with checkpoint and resume. Build with `cc -O3 -march=native -pthread -o LatticeLongSearch experiments/LatticeLongSearch.c -lm`, then run `./LatticeLongSearch -q 103 -a 65 -o run103` and `./LatticeLongSearch -q 84 -a 53 -o run84`. It uses every core unless `-j` is given, and rerunning the same command resumes from `<prefix>.ckpt`. [LatticeLongSearchCheck.py](LatticeLongSearchCheck.py) requires the eight known short counts and compares its prefixes by depth with `advance` from the pilot. The saved outputs for [period 103](LatticeLongSearch-103-65.result) and [period 84](LatticeLongSearch-84-53.result) report complete trees containing only the six known pairs. An [independent exact verifier](LatticeLongExact.cpp) reproduced every depth count and both catalogs. The [formal reductions and replay](../notes/lattice-2465.md#independent-verification-of-the-long-periods) use the signed map directly.

[LatticePaperChecks.c](LatticePaperChecks.c) holds two direct checks quoted in the [preprint](../paper/lattice-cycles.tex) that use only the definition of the map. `census D B` iterates every sorted tuple of dimension `D` in a box and counts the cycles reached by least period, which gives lower bounds for the counts. `box Q M` iterates every nonempty set of negative values down to `-M` and confirms that none first returns at tick `Q`. Build with `cc -O2 -fopenmp -o /tmp/lattice-checks experiments/LatticePaperChecks.c`, then run for example `/tmp/lattice-checks census 2 3000` and `/tmp/lattice-checks box 84 16`.

## Planar lattice cycles

[Lattice2465.py](Lattice2465.py) checks all 355,216 possible representatives of cycles with all-even fraction $24/65$ in one or two dimensions. It uses exact integer arithmetic, verifies four positive controls and fails on any undecided case. The [proof of coverage and results](../notes/lattice-collatz-review.md#exact-planar-enumeration) explain why this covers every period.

```sh
python3 -B experiments/Lattice2465.py
```

## One AND per cell on a ring

[OneAndRings.py](OneAndRings.py) replays the 1,500 two-bit draws from [part 6](../claude/review/checks/one_and_rings.py), checks every start at widths one through seven until the first failure, and compares the nonlinear survivors with the [table file](OneAndRings.txt) read by [Lean](../lean/OneAndRings.lean). The [proof and four-cell example](../results/one-and-rings.md) cover arbitrary widths. The audit defaults to the host CPU count.

```sh
python3 -B experiments/OneAndRings.py --jobs 128
```

[MovingBitReview.py](MovingBitReview.py) replays the seeds from [Claude’s moving-bit tests](../claude/review/checks/moving_bit_checks.py) in Python 3.10+ without NumPy. It checks every requested width for a nonzero stationary profile in the moving frame, then evaluates all starts in parallel as bit masks if needed. The script stops with an error if neither a witness nor extinction is established. A separate check counts all types of qualifying projections per draw. [Results and scope](../notes/one-and-moving-bit.md#relation-to-previous-work)

```sh
python3 -B experiments/MovingBitReview.py --jobs 128
```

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

## A clocked JK flip-flop

[CollatzFlipFlop.wls](CollatzFlipFlop.wls) checks all eight transitions and runs six consecutive commands. Run `WolframKernel -noinit -noprompt -script experiments/CollatzFlipFlop.wls` from the repository root.

Store $Q$ in the phase of the shortcut cycle $1\leftrightarrow2$. At each clock boundary the entire integer $x$ is either $2$ (low bit $Q=0$) or $1$ (low bit $Q=1$). Write fresh inputs $J,K$ into the two vacant bits above them. Then run twelve shortcut steps, continuing through $1$.

$$x_{\rm next}=T^{12}(x+4J+8K).$$

| $J$ | $K$ | Input and final integer for $Q=0$ | Input and final integer for $Q=1$ | Action |
|---:|---:|---|---|---|
| 0 | 0 | $2\to2$ | $1\to1$ | Hold |
| 1 | 0 | $6\to1$ | $5\to1$ | Set |
| 0 | 1 | $10\to2$ | $9\to2$ | Reset |
| 1 | 1 | $14\to1$ | $13\to2$ | Toggle |

Every result is ready for the next command with both input positions clear. Induction gives the JK rule for any command sequence. With $J=1$, the stored result is $\operatorname{NAND}(Q,K)$. The clock and new inputs come from outside. Only sample the state at clock boundaries. Without input writes the map just repeats the same phase at each sample. See [sources and scope](../PRIOR_ART.md#clocked-memory).

## Adding two words in one orbit

[CollatzAddition.py](CollatzAddition.py) checks two layouts using the same shortcut map $T$. Run `python3 -B experiments/CollatzAddition.py`. Both layouts accept unsigned operands of arbitrary width. Neither changes the seed between ticks. These are arithmetic deductions with small diagnostic checks. [Sources and the stricter serial question](../PRIOR_ART.md#addition-with-internal-carries) are under review.

### One tick with a local code

Write the inputs one above the other in binary. In each column independently, encode the bit pair $00,01,10,11$ as the two-bit digit $00,01,01,10$ respectively. This is a half-adder in each column. It forgets which operand supplied a lone one. It has no access to other columns.

Number columns from zero at the right. Write $U=\sum_{i=0}^{n-1}d_i4^i$ for the concatenated digits. Append three low bits `001` to get $x=8U+1$. Then

$$T(x)=12U+2,\qquad \lfloor T(x)/4\rfloor=3U.$$

In the multiplication by three, each base-four column receives a carry $c$. The low bit of $3d+c$ is the sum bit. Its carry to the next column equals the binary addition carry, as the six cases show.

| Digit $d$ | $3d+c$ for $c=0,1$ | Low bits | Carries to next column | Effect |
|---:|---:|---:|---:|---|
| 0 | 0, 1 | 0, 1 | 0, 0 | Clear the carry |
| 1 | 3, 4 | 1, 0 | 0, 1 | Pass it along |
| 2 | 6, 7 | 0, 1 | 1, 1 | Generate a carry |

Thus $(3d+c)\bmod2=(d+c)\bmod2$ and $\lfloor(3d+c)/4\rfloor=\lfloor(d+c)/2\rfloor$. Starting at the right with zero carry, induction gives every sum bit. Read positions $2,4,\ldots,2n+2$ of $T(x)$, counting from bit zero. The last position uses an implicit zero digit to collect overflow. A higher input column cannot change any sum bit below it. To supply an initial carry of one, append `011` instead, since $\lfloor T(8U+3)/4\rfloor=3U+1$.

For $7+1$, the input digits are $112$ in base four. The first column generates a carry and the two higher columns pass it along.

```text
        operands   111 and 001
       cell bits    01 01 10
            seed    01 01 10 001   = 177
       one tick   01 00 00 10 10   = 266
   selected bits   1  0  0  0      = 8
```

The clock counts Collatz steps. A single step can still require a carry across the whole machine word.

### Separate unmodified operands

To avoid even the half-adders, put the operands in separate fields. For $0\le a,b<2^n$ and $n\ge1$, set $m=n+2$, $B=2^m$, $k=2^n$. Then $3^k=1+BC$ for odd $C$. This starts at $3^2=1+8$ and squaring increases the exact power of two by one each time. Take $s=k(C^{-1}\bmod B)$. The binomial expansion gives $3^s\equiv1+B\pmod{B^2}$. The clock depends only on the width.

Use $x=2^s(1+2a+2Bb)-1$. This places $s$ low ones, a zero, the $n$ bits of $a$, two zeros, and the bits of $b$ in order from low to high. The first $s$ steps are odd because each removes one factor of two from $x+1$. Therefore

$$T^s(x)=3^s(1+2a+2Bb)-1\equiv 2a+B(1+2(a+b))\pmod{B^2}.$$

Both coefficients are smaller than $B$. Read the contiguous bits $m+1$ through $2m-1$ to recover the entire sum. The cost is high, with $2^n\le s<2^{2n+2}$ for both the tick count and the length of the padding of ones.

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
