# Lean modules

| File | Contents |
| --- | --- |
| [SmallMachineStateCount.lean](SmallMachineStateCount.lean) | Proves that an n-state scanning machine widens an input by at most n − 2 wires per tick, that every two-state machine therefore cycles on every input, and that the bound is attained for every n ≥ 2. [Argument](../notes/small-machine-state-count.md). |
| [CountdownFive.lean](CountdownFive.lean) | Proves that the five-state scanner reaches zero in exactly the number of ones in its input. Checks zero extension and both repeating block identities. |
| [CountdownCounter.lean](CountdownCounter.lean) | Implements a one-counter reader and proves its exact language on all marked words, including rejection of malformed inputs. |
| [CountdownSeparation.lean](CountdownSeparation.lean) | Proves that one counter certifies this scanner’s deadline while every finite-state countdown reader fails at any fixed slack. [Worked example and replay](../notes/countdown-block-probe.md#lean-verification). |
| [LatticeLongActive.lean](LatticeLongActive.lean) | Excludes all larger active counts using the lap product and an omitted residue modulo three. Includes short-period controls. |
| [LatticeLongActiveEval.lean](LatticeLongActiveEval.lean) | Proves that every signed orbit of least period 84 or 103 has respectively 53 or 65 active ticks. |
| [LatticeLongHeight.lean](LatticeLongHeight.lean) | Selects the active end of a maximizing plateau of the largest coordinate’s normalized height. |
| [LatticeLongCuts.lean](LatticeLongCuts.lean) | Justifies the starting magnitude bound and rejection of small odd coordinates by integer inequalities. |
| [LatticeReplay.lean](LatticeReplay.lean) | Executable search and split tree for independently checking a proposed catalog. |
| [LatticeReplayQueue.lean](LatticeReplayQueue.lean) | Proves that scheduling the same partition with a single queue of independent jobs gives the same result. |
| [LatticeReplayRows.lean](LatticeReplayRows.lean) | Proves the row filters and maximum test preserve every coordinate of an actual orbit. |
| [LatticeReplayWitness.lean](LatticeReplayWitness.lean) | Shows all active ticks keep a surviving witness and that the remaining tick budget suffices. |
| [LatticeReplaySound.lean](LatticeReplaySound.lean) | Proves a successful independent replay gives the signed count, assuming the active count and the numerical inequalities. |
| [LatticeReplayTargets.lean](LatticeReplayTargets.lean) | Specializes the count theorem to 11, 19, 84 and 103 with fixed bounds. |
| [LatticeReplayChecks.lean](LatticeReplayChecks.lean) | Replays short controls, rejects missing work, incomplete and duplicate catalogs, and tests the 65th witness. |
| [LatticeReplay84.lean](LatticeReplay84.lean) | Checks the five period-84 pairs by exhaustive replay. This is the expensive part of `--long both`. |
| [LatticeReplay103.lean](LatticeReplay103.lean) | Proves the signed count at 103 from a fresh exact search. Run `python3 -B paper/check-lattice-2465.py --only classification --long 103`. |
| [LatticeTable.lean](LatticeTable.lean) | Assembles all ten signed counting formulas in `table_counts`. [Full build and trust boundary](../notes/lattice-2465.md#independent-verification-of-the-long-periods). |
| [LatticeClassification.lean](LatticeClassification.lean) | Public theorems for the four period and frequency pairs, the nonnegative gap 47–148 and the signed counts. [Proof and trust boundary](../notes/lattice-2465.md#how-lean-verifies-the-classification-and-counts). |
| [LatticePeriodBase.lean](LatticePeriodBase.lean) | Defines least period, the four lengths and the set of distinct nonzero coordinates. |
| [LatticeOrbit.lean](LatticeOrbit.lean) | Proves that every phase of a cycle has the same return times. |
| [LatticeReduced.lean](LatticeReduced.lean) | Shared executable definitions of a signed tick, support comparison, subset selection and representative validation. |
| [LatticeCatalog.lean](LatticeCatalog.lean) | Lists 26 candidate supports and defines a stronger search that checks every compatible subset at a proposed stop. |
| [LatticeSupports.lean](LatticeSupports.lean) | Proves that the signed tuple and its support have the same branch decisions and returns. |
| [LatticeCanonical.lean](LatticeCanonical.lean) | Checks that all 26 supports return at their stated lengths and meet no listed phase earlier. |
| [LatticeReach.lean](LatticeReach.lean) | Shows that every trajectory in the frequency range reaches a listed support if the search succeeds. |
| [LatticePeriods.lean](LatticePeriods.lean) | Derives the period and frequency alternatives from the sweep, including the range below 149. |
| [LatticeNegative.lean](LatticeNegative.lean) | Gives a magnitude bound at a common phase of a negative return from exact power inequalities. Includes bounds for the original four lengths and 3, 11 and 19. |
| [LatticeSigned.lean](LatticeSigned.lean) | Uses kernel evaluation of all 512 subsets of the small signed box to exclude negative entries at the four least periods. |
| [LatticeMultiplicity.lean](LatticeMultiplicity.lean) | Constructs all lifts by positive multiplicities and zero padding, with counts given by Pascal’s recurrence. |
| [LatticeCounts.lean](LatticeCounts.lean) | Proves that each orbit has exactly one matching pair of time and representative index up to coordinate permutation. |
| [LatticeCatalogEval.lean](LatticeCatalogEval.lean) | Certifies the stronger search with a single `native_decide` invocation. |
| [LatticeMoreCounts.lean](LatticeMoreCounts.lean) | Counts the fixed points including the zero tuple in every finite dimension. |
| [LatticeNegativeSearch.lean](LatticeNegativeSearch.lean) | Proves that keeping only coordinates that return under a shared branch word preserves every genuine cycle. |
| [LatticeExtraCatalog.lean](LatticeExtraCatalog.lean) | Verifies the 40 additional nonempty supports at 3, 11 and 19, proves the counting implications and checks both smaller searches in the kernel. |
| [LatticeExtraCounts.lean](LatticeExtraCounts.lean) | Evaluates the period-19 search with `native_decide` and proves [the four additional signed counts](../notes/lattice-2465.md#four-additional-periods-checked-independently). |
| [LatticeClassChecks.lean](LatticeClassChecks.lean) | Tests counts, missing and redundant representatives and magnitude bounds at 84 and 103. Reports axioms for the audit. |
| [Lattice2465.lean](Lattice2465.lean) | Excludes the all-even fraction $24/65$ on every signed integer tuple cycle. [Verification and trust boundary](../notes/lattice-2465.md#lean-verification). From the repository root run `python3 -B paper/check-lattice-2465.py`. |
| [Lattice2465Base.lean](Lattice2465Base.lean) | Defines a candidate periodic trajectory, its maximum, counters and the required phase condition. |
| [Lattice2465Integer.lean](Lattice2465Integer.lean) | Defines the integer map, proves the high-frequency reduction and proves the frequency threshold below period 149 for nonzero nonnegative tuples. |
| [Lattice2465Repeat.lean](Lattice2465Repeat.lean) | Proves that any equal pair of states forces the target fraction on the intervening interval. |
| [Lattice2465Phase.lean](Lattice2465Phase.lean) | Rotates to a minimum height, bounds the maximum by 1191 and proves the prefix inequality. |
| [Lattice2465Search.lean](Lattice2465Search.lean) | Implements the search with a single checkpoint and a fuel cap that rejects unfinished branches. |
| [Lattice2465Masks.lean](Lattice2465Masks.lean) | Proves that retaining each actual coordinate preserves all past odd witnesses. |
| [Lattice2465Sound.lean](Lattice2465Sound.lean) | Derives the exclusion from the closed Boolean search result, using only standard axioms. |
| [Lattice2465Eval.lean](Lattice2465Eval.lean) | Evaluates all 1,192 roots with one `native_decide` invocation. |
| [Lattice2465Checks.lean](Lattice2465Checks.lean) | Tests signed steps, known returns, witness deletion, insufficient fuel and a complete tree in the kernel. Reports the axioms. |
| [BooleanStreams.lean](BooleanStreams.lean) | Defines wires, clocks and escape. Proves that for an orbit of finite words, escape is equivalent to absence of repetition. |
| [OneAndRings.lean](OneAndRings.lean) | Reads the [49 sampled two-bit tables](../experiments/OneAndRings.txt) and proves sharp two- and five-tick extinction bounds for arbitrary inverse neighbor maps. Run `lean OneAndRings.lean` here. |
| [BooleanIncrement.lean](BooleanIncrement.lean) | Proves the carry formula, the two-tick rule and escape by wire induction. |
| [BooleanShifts.lean](BooleanShifts.lean) | Proves the moving-wire law for left shift and classifies all cycles of the parity-controlled shift. |
| [BooleanCollatz.lean](BooleanCollatz.lean) | Equates the three nested full adders and branch gates to a three-state carry circuit. Proves preservation of finite live inputs. |
| [BooleanParity.lean](BooleanParity.lean) | Inverts finite and infinite parity traces, classifies two-tick returns and proves both truth values recur for live finite inputs. |
| [BooleanSmall.lean](BooleanSmall.lean) | Checks the eight-wire base case by Boolean lists and unrestricted-width feedback in the Lean kernel. |
| [BooleanTraceMemory.lean](BooleanTraceMemory.lean) | Proves that the exact synchronous parity encoder must distinguish every length of an initial run of true wires. |
| [BooleanBlocks.lean](BooleanBlocks.lean) | Propagates four-wire constraints, proves a width-dependent deadline for five-tick alarms and characterizes convergence using alternate observations of two low wires. |
| [BooleanRegeneration.lean](BooleanRegeneration.lean) | Proves period doubling, realizes every finite word beyond exhaustion and gives opposite event runs with the same stored state. |
| [BooleanExhaustion.lean](BooleanExhaustion.lean) | Splits the wires into state and unread part, characterizes the values held when a finite input runs out, and proves that every positive integer prime to three occurs after exhaustion. |
| [BooleanExtensions.lean](BooleanExtensions.lean) | Proves that inserting alternating pairs preserves cycle entry and contrasts this with the residual growth from solid true runs. |
| [CollatzCycleWords.lean](CollatzCycleWords.lean) | Proves that the affine endpoint equation forces the prescribed parities and gives an exact nontrivial-cycle test. |
| [CollatzCycleSpacing.lean](CollatzCycleSpacing.lean) | Proves the two-sided divisor and spacing bounds for arbitrary integer orbit windows, and checks the numerical inequalities for the 886-step example. |
| [CollatzCycleSplit.lean](CollatzCycleSplit.lean) | Factors the complete denominator for matched half lengths and odd counts and realizes all four factor outcomes. |
| [CollatzCycleComparators.lean](CollatzCycleComparators.lean) | Compares two arbitrary symbol strings through divisibility and proves the unique jointly accepted seed is 1. |
| [CollatzCycleSyndromes.lean](CollatzCycleSyndromes.lean) | Constructs a local inverse that lets the two factor tests read independently prescribed streams of residues modulo three. |
| [CollatzCycleModuli.lean](CollatzCycleModuli.lean) | Uses chosen moduli to test the two input bit counts independently and bounds the required slot size. |
| [CollatzCycleHull.lean](CollatzCycleHull.lean) | Bounds closed orbits of contracting blocks and recognizes nontrivial cycles using finite partial maps. |
| [CollatzDescent.lean](CollatzDescent.lean) | Defines the shortcut map, parity counts, and affine lifting. Proves the parity-word bijection and gives reusable descent certificates. |
| [CollatzMersenneReentry.lean](CollatzMersenneReentry.lean) | Constructs exact-nine ancestors of every target prime to three, concatenates genuine excursions, and proves the equivalence between eventual entry into a fast set and Collatz. |
| [CollatzNineOddCircuit.lean](CollatzNineOddCircuit.lean) | Gives the exact number of consecutive nine-odd, one-even blocks a particular positive seed can follow. |
| [CollatzReentryCofactor.lean](CollatzReentryCofactor.lean) | Proves an exact cofactor descent test and bounds how many consecutive variable-length runs can satisfy its length criterion. |
| [CollatzReentryWitness.lean](CollatzReentryWitness.lean) | Checks the complete list of visits to 511 modulo 512 from 37,375 and their ordinary hitting times. |
| [CollatzReentryDensity.lean](CollatzReentryDensity.lean) | Counts preimages, transfers positive lower density of failures to the exact-nine class, and derives the subsequence equivalence from an explicit fixed-target density hypothesis. |
| [CollatzDensityWindows.lean](CollatzDensityWindows.lean) | Bounds the number of blocks disrupted by failed mergers and checks the one-per-block and bounded-binary-suffix covering inequalities. |
| [CollatzBlockMix.lean](CollatzBlockMix.lean) | Relates the total number of misses to the number of poorly covered blocks and counts of disagreements at short shifts. |
| [CollatzSuffixBridge.lean](CollatzSuffixBridge.lean) | Compares two low-bit patterns on the same high part through a chain of balanced meetings, accounting for the difference in odd counts. |
| [CollatzInverseClock.lean](CollatzInverseClock.lean) | Transfers visits to 1 across balanced meetings and proves the exact saving in ordinary steps for a successful rotation. |
| [CollatzClockStrip.lean](CollatzClockStrip.lean) | Shows how crossing of odd-step counts constrains an entire family when contacts with either extreme lead to mergers. |
| [CollatzBlockAnchors.lean](CollatzBlockAnchors.lean) | Lifts synchronized blocks to arbitrary high bits, transfers visits, counts whole aligned blocks and proves that the predecessor sets of 5 and 85 are disjoint. |
| [CollatzDensityDiscrepancy.lean](CollatzDensityDiscrepancy.lean) | Compares a residue-class count with the global count at the same cutoff by counting adjacent label changes. |
| [CollatzDensityQuartet.lean](CollatzDensityQuartet.lean) | Checks the 148-step first arrival of four consecutive class members and proves their synchronized merger persists under every common higher-bit extension. |
| [CollatzDensityGuards.lean](CollatzDensityGuards.lean) | Checks three residue families in which two smaller-seed comparisons reduce to a single comparison at distance one. |
| [CollatzGrowingCompanions.lean](CollatzGrowingCompanions.lean) | Constructs a comparison seed matching any prescribed number of low bits, bounds the remaining displacement, and checks a merger of 314,879 with the smaller seed 109,567. |
| [CollatzMergerSignature.lean](CollatzMergerSignature.lean) | Classifies balanced meetings for convergent pairs, certifies three permanent misses, and proves necessary congruences for a globally least counterexample. |
| [CollatzCompanionExclusions.lean](CollatzCompanionExclusions.lean) | Checks three binary suffixes forcing smaller-companion mergers and the ternary divisibility restriction on a globally least counterexample. |
| [CollatzVisitBudget.lean](CollatzVisitBudget.lean) | Proves descent with at most 11 simultaneous low-bit events per 43 ticks over a prefix, and equivalence of the unrestricted test to Collatz. |
| [CollatzParityExclusion.lean](CollatzParityExclusion.lean) | Bounds the endpoint of an orbit avoiding 1 and relates its odd count to the number of visits to 3 modulo 4. |
| [CollatzGrayGaps.lean](CollatzGrayGaps.lean) | Reads the next odd gap from trailing Gray ones, checks the three-bit aligned-pair residues, and proves how the Gray word extends at $4x+1$. |
| [CollatzBlockHandoffBudget.lean](CollatzBlockHandoffBudget.lean) | Proves the two-block odd-count test for every seed above one and the exact first descent of $39+256q$. |
| [CollatzBlockHandoff.lean](CollatzBlockHandoff.lean) | Decides the earliest possible endpoint descent among extensions and gives arbitrarily high starts attaining the sharp first-drop time after an all-odd prefix. |
| [CollatzBlockHandoffOffset.lean](CollatzBlockHandoffOffset.lean) | Bounds a parity word's additive term and translates a factor-two slope bound into a strict drop at the specified endpoint. |
| [CollatzRunDescent.lean](CollatzRunDescent.lean) | Evaluates all-odd runs from $2^rq-1$ and subsequent halving runs. Tracks odd counts and proves bucket-drop bounds. |
| [CollatzBucketBounds.lean](CollatzBucketBounds.lean) | Relates convergence to per-width descent bounds. Checks small buckets and constructs delayed first drops. |
| [CollatzCoalescence.lean](CollatzCoalescence.lean) | Gives exact mergers for neighboring or related inputs and transfers convergence through a common future. |
| [CollatzCoefficient.lean](CollatzCoefficient.lean) | Gives the affine carry formula, bounds runs of expanding parity blocks, and compares inverse costs after a common future. |
| [CollatzSecondBlock.lean](CollatzSecondBlock.lean) | Proves the shifted carry identity, its error and floor bounds at a record low of the multiplier, and the odd-step surplus forced by an interval without a new record. |
| [CollatzBalancedRecord.lean](CollatzBalancedRecord.lean) | Bounds the shifted carry by less than two units at a minimum of the parity balance, recovers the exact odd state, and gives a conditional descent test for the full $5r$ window. |
| [CollatzCutObstruction.lean](CollatzCutObstruction.lean) | Proves the odd-step surplus for any seed at least three that never descends and the two directions of the bounded-cut test given prefix occurrence. |
| [CollatzUniversalReturn.lean](CollatzUniversalReturn.lean) | Proves the equivalence of the unrestricted 7/13 return test and convergence, and gives a counterexample to the bit-length deadline in each width. |
| [CollatzZeroTail.lean](CollatzZeroTail.lean) | Bounds the additive correction on high, nonrepeating orbits. Proves a multiplier obstruction in every sufficiently large bit length and an equivalent test for eventual periodicity on arbitrarily large bands. |
| [CollatzTailControl.lean](CollatzTailControl.lean) | Proves affine lifting with a variable additive constant and exhibits a finite-input 7/13 failure for the shortcut $3n+5$ map. |
| [CollatzRosser.lean](CollatzRosser.lean) | Derives both Rosser unprovability conclusions and transfers them along internally proved equivalences in an abstract proof system. |
| [CollatzUnitGuard.lean](CollatzUnitGuard.lean) | Proves the one-unit rule, time and width bounds, an increasing odd orbit for a bad code, and rigidity under the first parity split. |
| [CollatzDyadicGuard.lean](CollatzDyadicGuard.lean) | Constructs cycle traps preserving binary refinement. Proves halting equivalences for a terminating baseline and the exact Collatz baseline. |
| [CollatzRegisterTable.lean](CollatzRegisterTable.lean) | Verifies a finite affine representation of register instructions and checks register updates using coprime factors. |
| [CollatzSparseMachine.lean](CollatzSparseMachine.lean) | Embeds a source map in sparse exceptional classes. Proves entry from every positive start, simulation, repetition transfer and finite table preservation. |
| [CollatzIndependence.lean](CollatzIndependence.lean) | Proves density zero, the bounded and unbounded 7/13 equivalences, and two rigidity results. Combines the Rosser and register constructions with explicit hypotheses. |
| [CollatzTwoUnit.lean](CollatzTwoUnit.lean) | Derives periodicity of bounded changes from binary refinement, proves a sharp density lower bound and classifies the five rules within two units. Proves that no injective relabeling embeds the ordinary map in the surviving alternative. |
| [CollatzShortConjugacy.lean](CollatzShortConjugacy.lean) | Transfers short-gap minimum bounds and verifies a family of returns through long gaps. |
| [CollatzPairedCollision.lean](CollatzPairedCollision.lean) | Certifies simultaneous 35-clock mergers and excludes the larger starts at every horizon. |
| [CollatzTernaryHistory.lean](CollatzTernaryHistory.lean) | Recovers ternary digits from gap histories and proves exact decoding for short Collatz gaps. |
| [CollatzHankelBox.lean](CollatzHankelBox.lean) | Finds a small nonzero integer relation on a rectangular array and propagates it along a rational recurrence. |
| [CollatzHankelGrowth.lean](CollatzHankelGrowth.lean) | Turns the dyadic divisibility of the scaled orbit into an endpoint bound and a linear lower bound on recurrence order. |
| [CollatzOrderJump.lean](CollatzOrderJump.lean) | Proves the rational Berlekamp–Massey jump rule, extension with fixed coefficients and the consequences of an eventual half-length bound. |
| [CollatzRepeatOrder.lean](CollatzRepeatOrder.lean) | Converts an orbit repeat to a recurrence and proves the exact eventual order for trajectories entering the usual cycle. |
| [CollatzOrderDichotomy.lean](CollatzOrderDichotomy.lean) | Equates sublinear order with orbit repetition and characterizes low-order subsequences through later jumps. |
| [CollatzSpanBound.lean](CollatzSpanBound.lean) | Proves a dimension bound by integer elimination for vectors separated by linear forms. |
| [CollatzQuadratic.lean](CollatzQuadratic.lean) | Proves that a homogeneous Boolean identity on two coordinates of a linear system propagates after a quadratic number of tests. |
| [CollatzLinearContinuation.lean](CollatzLinearContinuation.lean) | Extends a finite recurrence to an infinite sequence obeying the two allowed ordinary Collatz corrections. |
| [CollatzBitRealize.lean](CollatzBitRealize.lean) | Removes a fixed multiplier from dyadic tests and proves the tests uniquely select the ordinary Collatz trajectory. |
| [CollatzIntegerRigidity.lean](CollatzIntegerRigidity.lean) | Identifies a legal recurrent continuation with the actual integer orbit via a small polynomial relation. |
| [CollatzOrderBounds.lean](CollatzOrderBounds.lean) | Certifies repetition from a single prefix, bounds both ends of the order range and proves a half-order point exists in each doubling interval. |
| [CollatzOrderExamples.lean](CollatzOrderExamples.lean) | Checks first entry and derives the exact eventual order for seed 27 under both rules. |
| [CollatzRankExample.lean](CollatzRankExample.lean) | Proves an exponential lower envelope and high recurrence order for finite Mersenne prefixes. |
| [CollatzSparseEvens.lean](CollatzSparseEvens.lean) | Expands the shifted orbit into a positive sum. Deduces superlogarithmic growth of the even count from an explicit Diophantine hypothesis. |
| [CollatzBalancedPairs.lean](CollatzBalancedPairs.lean) | Realizes a two-digit base-9/8 rule on both maps and proves uniqueness of sums of up to seven terms on an infinite path. |
| [CollatzPairDigits.lean](CollatzPairDigits.lean) | Tests the next pair in ternary and the previous pair in binary. Verifies the update on appending a digit group. |
| [CollatzPairWindows.lean](CollatzPairWindows.lean) | Classifies every mixed past and future window, proves conservation of its quotient and shows that the two extensions commute. |
| [CollatzPairScale.lean](CollatzPairScale.lean) | Compares two rounding orbits at scale seven and proves that $w$ and $7w$ both survive $k$ pairs exactly when $8^k$ divides $w$. |
| [CollatzPairBitPlanes.lean](CollatzPairBitPlanes.lean) | Decomposes every residue into three weighted aligned-pair residues and proves uniqueness and consistency at shorter widths. |
| [CollatzPairColumnBalance.lean](CollatzPairColumnBalance.lean) | Proves the constant-column divisibility test for any list of windows and verifies the three-window and weighted seed bounds. |
| [CollatzPairCarry.lean](CollatzPairCarry.lean) | Computes the same signed carry from either end of a Boolean word and identifies the two rounding remainders with actual digits. |
| [CollatzPairPascal.lean](CollatzPairPascal.lean) | Characterizes fixed positive seeds by five eventual Pascal identities and proves a wider region of agreement on a physical path. |
| [CollatzPairGap.lean](CollatzPairGap.lean) | Transports signed comparisons along a path and proves an integer lower bound for every polynomial positive at 9/8. |
| [CollatzPairCertificate.lean](CollatzPairCertificate.lean) | Combines three power-sum comparisons into a kernel-checked seed bound for 281 aligned pairs. |
| [CollatzPairOrder.lean](CollatzPairOrder.lean) | Bounds rational recurrence order of the raw pair bits using divisibility at both ends of a window. |
| [CollatzPairTests.lean](CollatzPairTests.lean) | Forces a Pascal defect, bounds the complexity of a band of agreement and checks the 40-pair witness. |
| [CollatzPairNo11.lean](CollatzPairNo11.lean) | Decodes zero runs between isolated ones and proves the equivalence with two residue classes modulo 17. |
| [CollatzPairNo11Rank.lean](CollatzPairNo11Rank.lean) | Builds positive paths that return to the same exact power-of-two divisibility after a block containing all three phase transitions. |
| [CollatzPairNo11Order.lean](CollatzPairNo11Order.lean) | Uses nonadjacent coefficient sums to strengthen the ordering inequalities at every cut. |
| [CollatzPairNo11Certificate.lean](CollatzPairNo11Certificate.lean) | Checks the stronger finite seed bound for 281 pairs with isolated one labels. |
| [CollatzPairIsolatedPulse.lean](CollatzPairIsolatedPulse.lean) | Constructs positive seeds with one isolated label 1 and arbitrarily long prescribed zero padding. |
| [CollatzPairLocalRecoding.lean](CollatzPairLocalRecoding.lean) | Checks weighted-word uniqueness and the shapes permitted by one- and two-pulse tests. |
| [CollatzPairRecodingBridge.lean](CollatzPairRecodingBridge.lean) | Translates the padding on two integer paths into an exact equation for the labels near the pulse. |
| [CollatzPairLocalDescent.lean](CollatzPairLocalDescent.lean) | Gives one finite input for each lookahead width on which every realizable recoding starts at least as high. |
| [CollatzPairRecodingPast.lean](CollatzPairRecodingPast.lean) | Extends the obstruction to past and future windows, freely chosen startup labels, and fixed low binary and ternary digits of the state. |
| [CollatzNearestInteger.lean](CollatzNearestInteger.lean) | Recovers the integer boundary state and pair label from the rounded coordinate and its sign. |
| [CollatzNearestSigns.lean](CollatzNearestSigns.lean) | Characterizes existence of an infinite aligned path by exact inequalities between pairs of rounded integers. |
| [CollatzNearestShadow.lean](../mathlib/CollatzNearestShadow.lean) | Constructs the unique real parameter for a path and bounds the signed errors when ones are isolated. Uses Mathlib. |
| [CollatzNearestEquivalence.lean](../mathlib/CollatzNearestEquivalence.lean) | Proves the full real equivalence, the floor decoder, strict endpoint exclusion and the isolated-ones sign test. Uses Mathlib. |
| [CollatzAlternatingCertificate.lean](CollatzAlternatingCertificate.lean) | Checks all eleven natural matrix comparisons and bounds the number of alternating end updates in any derivation. |
| [CollatzPeriodicCenters.lean](CollatzPeriodicCenters.lean) | Constructs phase centers and identifies the common register read by the two sides of each periodic end update. |
| [CollatzPeriodicDigitRules.lean](CollatzPeriodicDigitRules.lean) | Proves the digit swaps, leading conversions, finite register bounds and strict boundary comparisons for any prescribed period. |
| [CollatzAlternatingDescent.lean](CollatzAlternatingDescent.lean) | Constructs arbitrarily large downward jumps of an alternating rank between two increasing inputs in the same residue class. |
| [CollatzAlternatingValuation.lean](CollatzAlternatingValuation.lean) | Computes the exact alternating double-step count and separates the counts of prescribed ternary suffixes. |
| [CollatzAlternatingRank.lean](CollatzAlternatingRank.lean) | Proves that finite natural matrix upper bounds overestimate the count without limit on some short-lived inputs with a fixed suffix. |
| [CollatzPairFactorSeparation.lean](CollatzPairFactorSeparation.lean) | Bounds repeated label blocks and prefixes tiled by two words of unequal or equal lengths. |
| [CollatzInterleavedRepeats.lean](CollatzInterleavedRepeats.lean) | Bounds Thue–Morse matches at every shift and proves the scaled repetitions at positions four and eight times a power of two. |
| [CollatzMarkerSchedule.lean](CollatzMarkerSchedule.lean) | Interleaves Thue–Morse with a marker of period 257 and proves that all repeated blocks pass the aligned-pair seed inequality with a single bound. |
| [CollatzMarkerProjection.lean](CollatzMarkerProjection.lean) | Excludes a Thue–Morse sequence interleaved with any periodic sequence of nonnegative integers in the aligned recurrence from a positive seed. |
| [CollatzGapLanguage.lean](CollatzGapLanguage.lean) | Counts visits on two-gap paths and paths admitted by the paired automaton. |
| [CollatzBalancedGaps.lean](CollatzBalancedGaps.lean) | Proves a linear seed bound in the multiplier band from one to two and a growing bound in widening bands, allowing repeated states. |
| [CollatzGapCorrection.lean](CollatzGapCorrection.lean) | Controls additive corrections using sparse visits and a product over distinct odd values. |
| [CollatzSeedBound.lean](CollatzSeedBound.lean) | Derives a finite seed inequality and uniform growth with the number of moderate multipliers. |
| [CollatzGapWeight.lean](CollatzGapWeight.lean) | Bounds the number of fast gap windows by weighted parity counting. |
| [CollatzGapOccupancy.lean](CollatzGapOccupancy.lean) | Removes restrictions on gap sizes by mapping long windows to smaller states. |
| [CollatzMinimumSeed.lean](CollatzMinimumSeed.lean) | Proves the equivalence with convergence and isolates the cycle and fast-growth cases. |
| [CollatzReturnDensity.lean](CollatzReturnDensity.lean) | Bounds the number of high odd counts at width $13m$ by $7883^m$ out of $8192^m$ residues. |
| [CollatzParityBudget.lean](CollatzParityBudget.lean) | Proves convergence of the one-unit parity-window rule and the equivalence between eventual agreement at every input and Collatz. |
| [CollatzNaturalApprox.lean](CollatzNaturalApprox.lean) | Proves parity refinement, the finite test, the five-cycle family and failure despite arbitrary finite agreement. |
| [CollatzThreeExit.lean](CollatzThreeExit.lean) | Separates exit from multiples of 3 from convergence on the remaining inputs. Proves rigidity under binary refinement. |
| [CollatzBoundedError.lean](CollatzBoundedError.lean) | Proves that sublinear error on a finite table is bounded and limits fixed-time multiplication along all trajectories. |
| [CollatzPowerPrefixes.lean](CollatzPowerPrefixes.lean) | Proves bounded gaps between occurrences of any fixed binary prefix, completes the equivalence, and derives Collatz from arbitrarily long runs of successful endpoint tests. |
| [CollatzReachableCut.lean](CollatzReachableCut.lean) | Narrows the conditional descent test using the original start, the residue modulo three, the deficit, and the resulting exponent bound. |
| [CollatzTiltedCarry.lean](CollatzTiltedCarry.lean) | Bounds the ordinary carry at a minimum of the 7/13 balance using a potential with thirteen initial values. |
| [CollatzTiltedWidth.lean](CollatzTiltedWidth.lean) | Bounds the record time and the binary width using the actual height and the inequality $100\cdot3^{41}\le99\cdot2^{65}$. |
| [CollatzTiltedRecord.lean](CollatzTiltedRecord.lean) | Recovers the rounded odd state and derives the necessary full-width surplus from a failed descent. |
| [CollatzTiltedFamily.lean](CollatzTiltedFamily.lean) | Proves the first three shortcuts, the parameter lift, and arbitrarily long prescribed odd runs even for $r\equiv13\pmod{24}$. |
| [CollatzTiltedDensity.lean](CollatzTiltedDensity.lean) | Computes an exact weighted sum over consecutive parameters and bounds the number of missed deadlines. |
| [CollatzTiltedChecks.lean](CollatzTiltedChecks.lean) | Checks the finite sparse-digit certificate in the Lean kernel. This step took about 94 seconds on the development machine. |
| [CollatzTiltedSparse.lean](CollatzTiltedSparse.lean) | Proves correctness and coverage of the certificate, including the two initial exceptions. |
| [CollatzTiltedDelay.lean](CollatzTiltedDelay.lean) | Forces a delay in every dyadic interval and shows that a failed descent on the certified family requires a record at time seven or later. |
| [CollatzAdaptiveProbe.lean](CollatzAdaptiveProbe.lean) | Recovers the current odd count of a live prefix from its Boolean return answers on finite continuations. |
| [CollatzAdaptiveSeparation.lean](CollatzAdaptiveSeparation.lean) | Calculates the exact power of two in the difference of two diagonal sums of four seeds. |
| [CollatzAdaptiveBranch.lean](CollatzAdaptiveBranch.lean) | Constructs an infinite branch, characterizes the visited nodes, and proves that all positive width misses are visited. |
| [CollatzAdaptiveMemory.lean](CollatzAdaptiveMemory.lean) | Distinguishes every pair of live prefixes by a bounded common extension and exhibits exponentially many necessary states. |
| [CollatzControlInverse.lean](CollatzControlInverse.lean) | Constructs a preimage with $m$ odd ticks in at most $4m$ steps for a positive target prime to three. |
| [CollatzControlOrder.lean](CollatzControlOrder.lean) | Identifies exactly when two powers of three agree on $h\ge3$ low bits. |
| [CollatzPrefixControl.lean](CollatzPrefixControl.lean) | Bounds the length of a low word selecting an affine operation on every possible high word at once. |
| [CollatzControlSymmetry.lean](CollatzControlSymmetry.lean) | Proves that a Boolean function flipping at half its period has no nonidentity affine symmetry with slope a power of three. |
| [CollatzDelayedControl.lean](CollatzDelayedControl.lean) | Encodes, distinguishes and realizes the parity response functions after a fixed extra delay. |
| [CollatzRecodingMath.lean](CollatzRecodingMath.lean) | Proves shared facts about odd slopes and finite injections. |
| [CollatzMultiplierCore.lean](CollatzMultiplierCore.lean) | Defines the normalized shortcut and one-tick conjugacies through a finite width. |
| [CollatzMultiplierWitness.lean](CollatzMultiplierWitness.lean) | Proves the balanced endpoint construction for all odd multipliers at least three. |
| [CollatzMultiplierBound.lean](CollatzMultiplierBound.lean) | Uses two mergers to distinguish exponentially many tables at one cut. |
| [CollatzMultiplierMachine.lean](CollatzMultiplierMachine.lean) | Defines a reversible binary transducer with an explicit finite state budget. |
| [CollatzMultiplierRun.lean](CollatzMultiplierRun.lean) | Proves truncation, composition, inversion and the decomposition at a cut. |
| [CollatzMultiplierScale.lean](CollatzMultiplierScale.lean) | Implements scaling by a ratio of odd signed integers with a bounded carry. |
| [CollatzMultiplierClock.lean](CollatzMultiplierClock.lean) | Checks that scaling preserves each tick for a common multiplier. |
| [CollatzMultiplierExists.lean](CollatzMultiplierExists.lean) | Proves existence and uniqueness by parity orientation at finite precision for normalized rules. |
| [CollatzMultiplierTrie.lean](CollatzMultiplierTrie.lean) | Realizes a finite binary isometry using states indexed by prefixes. |
| [CollatzMultiplierClassification.lean](CollatzMultiplierClassification.lean) | Proves finite-width existence, a quantitative bound for signed constants and both versions of the classification. |
| [CollatzMultiplierAudit.py](../experiments/CollatzMultiplierAudit.py) | Builds the general and specialized proofs in a temporary directory and checks their axioms. |
| [CollatzRecodingWitness.lean](CollatzRecodingWitness.lean) | Constructs $2^m$ different endpoints with $m$ odd and $m$ even ticks. |
| [CollatzRecodingLift.lean](CollatzRecodingLift.lean) | Carries a balanced parity prefix through a finite-width translator to $5x+1$. |
| [CollatzRecodingCost.lean](CollatzRecodingCost.lean) | Uses the merger of 1 and 4 to prove the memory lower bound at the cut. |
| [CollatzRecodingExists.lean](CollatzRecodingExists.lean) | Constructs translations of either parity orientation and proves uniqueness at every precision. |
| [CollatzRecodingChecks.py](../experiments/CollatzRecodingChecks.py) | Checks six recodings at widths 6, 10, 14 and 18 and reproduces the example. |
| [CollatzDigitEnvelope.lean](CollatzDigitEnvelope.lean) | Proves the sharp bound $T^k(a)+1\leq 3^s$ for $a<2^k$ with $s$ odd steps. Develops quotient bounds and width-extension cutoffs. |
| [CollatzWidthGrowth.lean](CollatzWidthGrowth.lean) | Counts parity weights and bounds the image of the $5m$-bit range. Derives width escape and polynomial-growth repetition bounds. |
| [CollatzOddMersenneBasics.lean](CollatzOddMersenneBasics.lean) | Proves exact early steps for odd-exponent Mersenne starts and a smaller-ancestor construction for exponents congruent to $5$ modulo $6$. |
| [CollatzMersenneGapTwo.lean](CollatzMersenneGapTwo.lean) | Joins an odd Mersenne exponent and its successor two steps after their respective crests, with equal total odd counts. |
| [CollatzMersenneObstacle.lean](CollatzMersenneObstacle.lean) | Proves early extremality for odd-exponent Mersenne starts and lower bounds on odd steps needed by a smaller source to join them. |
| [CollatzMersenneRigidity.lean](CollatzMersenneRigidity.lean) | Separates affine slopes and offsets in bounded post-crest windows. Shows when a collision forces equal suffix clocks and lifts to other exponent classes. |
| [CollatzMersenneClockGap.lean](CollatzMersenneClockGap.lean) | Reduces merger alignment to a finite comparison of powers of two and three. Proves a stronger test for meetings above the original start and verifies the separation factor 75 through clock 64. |
| [CollatzMersenneOddBudget.lean](CollatzMersenneOddBudget.lean) | Bounds growth while inputs stay at or above 63 and proves the 55% descent criterion for Mersenne starts. |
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

## Three-state proof audit

For the [24 representatives](../notes/small-machine-methods.md), run
`python3 -B claude/machines/audit_methods.py` from the repository root.
For the [17169 solution](../notes/17169-weighted.md) including the arithmetic
equations and the axiom check, run `python3 -B claude/machines/audit_17169.py`.
For the [exact cycle list and time bound](../notes/17169-cycles.md), run
`python3 -B claude/machines/audit_17169_cycles.py`. This rebuilds the entire
proof, including the 9,890-row certificate, and rejects any dependency
outside `propext`, `Classical.choice` and `Quot.sound`.
For [Claude's state prices on 23649](../notes/23649-state-price.md) and
the transfers to 11502 and 28940, run `python3 -B claude/machines/audit_23649.py`.
For [the two-zero proof and the gap rewrite](../notes/run-readings.md),
run `python3 -B claude/machines/audit_run_readings.py`.
For the [general scanner duality theorem, escape equivalence and common proof of the 315 and 321 cycle counts](../notes/scanner-duality.md#replay),
run `lake build --wfail ScannerDuality ScannerDualityPairs ScannerDualityExchange`.
The note includes the kernel replay and axiom checks.
For the [1494 boundary invariant and its limitations](../notes/1494-boundary-invariant.md#replay),
run `lake build --wfail SmallMachine1494BoundaryControl`.
The rank table and graph membership are separate computational checks.
For [the four disagreement patterns on 1494](../notes/1494-swap-runs.md#replay),
run `lake build --wfail SmallMachine1494SwapOrbit SmallMachine1494SwapExamples`.
The three-tick rank check is a separate Python certificate.
For [the propagation lemma and the two finite-window bounds](../notes/1494-propagation.md#replay),
run `lake build --wfail SmallMachine1494WindowOrbit`. The checked-in resolution traces need only Lean.
For [1494 with the lowest bit free](../notes/1494-free-bit.md#replay),
run `lake build --wfail SmallMachine1494EveryCut SmallMachine1494Lift SmallMachine1494FreeRay`.
These targets import the exchange, projection and finite witness proofs.
For the [symbolic lift criterion and the direct five-state lower bound](../notes/1494-symbolic-search.md#replay),
run `lake build --wfail SmallMachine1494SymbolicBound`. The SAT exclusion through eight states is separate.
For [the 1494 memory bounds and exact first-record thresholds](../notes/1494-symbolic-depth.md#replay),
build `SmallMachine1494SymbolicSix`, `SmallMachine1494SymbolicEleven` and
`SmallMachine1494SymbolicTwelve` with `lake build --wfail`. Lean checks the general record-gap
bound, both control choices after returns to zero, the nine-tick exclusion and both positive paths.
The [eleven-state proof](SmallMachine1494SymbolicEleven.lean) uses ten incompatible cuts.
The [twelve-state proof](SmallMachine1494SymbolicTwelve.lean) checks the depth-14
filter and exhausts the tree with eleven-cut witnesses or a
[fifteen-cut coloring obstruction](SmallMachine1494SymbolicCore.lean) on a common suffix.
For the exponential word count and fixed-product obstruction, run
`lake build --wfail SmallMachine1494SymbolicGrowth SmallMachine1494SymbolicProducts`.
The [fixed-sample cut counts](../notes/1494-symbolic-cuts.md) are separate Python checks.
For [the four-cut clique, five-color theorem and six-state lower bound](../notes/1494-compulsory-cuts.md#replay),
run `lake build --wfail SmallMachine1494SymbolicAnchors`. This also checks the
depth-six filter in both directions, the exact list of 89 nonempty factors and
the first-arrival normalization theorem. The fixed-offset measurements are separate Python checks.
For [individual path colors and the chain transfer](../notes/1494-individual-cuts.md#replay),
run `lake build --wfail SmallMachine1494SymbolicContrast SmallMachine1494SymbolicStageColors`.
The minimum number of colors on the final word is five at both depths five and six.
For the [equal-successor rule](../notes/1494-individual-cuts.md#can-eleven-colors-respect-deterministic-transitions)
and the [thirteen-state lower bound](SmallMachine1494SymbolicThirteen.lean), run
`lake build --wfail SmallMachine1494SymbolicThirteen`. Lean verifies the depth-15 filter,
every branch with record gaps at most sixteen and the [two lists of cuts](SmallMachine1494SymbolicDetBlock.lean)
that exclude deterministic eleven-colorings on a block common to all eight exceptions.
The [replay instructions](../notes/1494-individual-cuts.md#replay) include optional Python and Z3 checks.
For the [fourteen- and fifteen-state bounds and the fixed-depth limitation](../notes/1494-deterministic-memory.md),
run `lake build --wfail SmallMachine1494SymbolicFifteen SmallMachine1494SymbolicBoundedDepth`.
These check the restart after returns to zero, the table of impossible continuations,
the depth-15 record tree, all 22 coloring exclusions and a general bound at fixed depth.
The [replay instructions](../notes/1494-deterministic-memory.md#replay) also give the independent
arithmetic and Z3 checks and the separate positive coloring example.
For the [sixteen-state lower bound](../notes/1494-deterministic-memory.md#sixteen-states-at-depth-16),
run `lake build --wfail SmallMachine1494SymbolicSixteen`. The [main theorem](SmallMachine1494SymbolicSixteen.lean)
uses the depth-16 filter, both children of each fork and 23 deterministic coloring exclusions.
Neither the candidate list nor any solver result enters as a premise.
For the [seventeen-state lower bound](../notes/1494-deterministic-memory.md#seventeen-states-by-repeating-a-loop),
run `LEAN_NUM_THREADS=2 lake build --wfail SmallMachine1494SymbolicSeventeen SmallMachine1494SymbolicPowerChecks`.
The [transfer](SmallMachine1494SymbolicPowerTransfer.lean) uses the closed ray to justify every power
of a loop. The [main proof](SmallMachine1494SymbolicSeventeen.lean) checks the gap-22 tree and
133 block exclusions using powers up to six. The two ordinary splice survivors are separate
[computational controls](../experiments/rigidity1494/check_seventeen.py).
For the [infinite-path criterion](../notes/1494-deterministic-memory.md#one-infinite-path-for-a-fixed-budget),
run `lake build --wfail SmallMachine1494SymbolicRayCuts SmallMachine1494SymbolicRayLifts SmallMachine1494SymbolicFalseLoop`.
These prove compactness for fixed deadlines and colors, the obstruction to bounded starts,
and coherent lifts for each individual crossing. Exclusion of all finite palettes remains open.
For the [1494 two-loop criterion and short exclusions](../notes/1494-two-loops.md#replay),
run `lake build --wfail SmallMachine1494SymbolicLoopBranches SmallMachine1494SymbolicLoopChecks SmallMachine1494SymbolicLoopBound`.
These check closure under observed transitions, infinite histories for individual branches,
the bound on graph return lengths and the exclusion of noncommuting returns of length at most two.
For the [1494 lookahead game](../notes/1494-lookahead.md#replay),
run `lake build --wfail SmallMachine1494LookaheadControl SmallMachine1494LookaheadLimit`.
The kernel verifies the fixed-depth game, block reductions, compactness and the exact
`000` / `21` threshold for every depth and window. The numerical proof packs sets of
boundaries into integers and has no external solver or Python dependency.
For the [1494 right wall, fixed intervals and lap profiles](../notes/1494-right-wall.md#replay),
run `lake build --wfail SmallMachine1494RightOrbit`. These general bounds use induction.
For the [315 classification, absorption and ranking proofs](../notes/315-independent.md#reproduction-and-limits),
run `python3 -B experiments/SmallMachine315Audit.py` to build from source,
replay the modules with `leanchecker` and audit the public theorems.
For the [321 zero-run proof](../notes/321-zero-runs.md), run
`python3 -B claude/machines/audit_321.py`. The script rebuilds the
classification and both transfers, applies the same axiom check and
compares 1,024 inputs with a Python decoder.
For [25902, 10257, 13377 and 28350](../notes/25902-28350-zero-runs.md), run
`python3 -B claude/machines/audit_zero_runs.py`. This includes a clean
build, kernel replay, axiom check and independent comparisons on all
four tables.
For the [17262 classification and transfers](../notes/17262-zero-positions.md),
run `python3 -B claude/machines/audit_17262.py`. For the [alternating tails,
conserved triples and the two transfers from 10134](../notes/three-table-arguments.md),
run `python3 -B claude/machines/audit_three_tables.py`. The latter builds
from source, replays the three new modules, audits 40 theorems and checks
the encoding on 1,024 inputs.

| File | Contents |
| --- | --- |
| [SmallMachine20358Cut.lean](SmallMachine20358Cut.lean) | Reduces the full extension test for scanners that copy or flip a bit and flush on zeros to readings at a single tick. |
| [SmallMachine20358Finite.lean](SmallMachine20358Finite.lean) | Proves that one bit first fails at padded width 5 and that two suffice through width 8 for every continuation on 20358. |
| [SmallMachine20358Words.lean](SmallMachine20358Words.lean) | Checks a false match on unrestricted words, excludes CC and CBA in real columns and rules out CBB at a cut leaving zero. |
| [SmallMachine20358Sibling.lean](SmallMachine20358Sibling.lean) | Proves the [necessary condition for a two-bit tie](../notes/20358-two-bits.md) using the last disagreement and the opposite input bit. The exclusion hypothesis fails. |
| [SmallMachine20358NoTwo.lean](SmallMachine20358NoTwo.lean) | Claude’s two-bit counterexample at width 31 and an obstruction at child width 32 for every precision. |
| [SmallMachine1611Window.lean](SmallMachine1611Window.lean) | Proves that a nonescaping orbit after reaching seven bits must eventually show 1001000 every fourth tick, and proves the converse. |
| [SmallMachine1611Table.lean](SmallMachine1611Table.lean) | Verifies all 8,192 window ranks and counts the 579 survivors under freely chosen scanner states. |
| [SmallMachine1611.lean](SmallMachine1611.lean) | Proves the sharp 16-tick bound and the [obstruction on seed 4](../notes/1611-window.md). Escape remains open. |
| [SmallMachineWidthAudit.lean](SmallMachineWidthAudit.lean) | Proves sufficiency of the width inequality, reduces the grid to two tests, excludes both on all 24 and formalizes the arbitrary-floor obstruction through tick 31 for 1494. |
| [SmallMachineWeightAudit.lean](SmallMachineWeightAudit.lean) | Uses lists of actual transitions to rule out positive window prices with signed endpoint corrections. |
| [SmallMachineCostWindow.lean](SmallMachineCostWindow.lean) | Interprets a sixteen-entry scan cost with a positive initial register as a four-bit window score. |
| [SmallMachine23649.lean](SmallMachine23649.lean) | Uses nine pairs of states to prove the price never rises and bounds every iterate of 23649. |
| [SmallMachine315Price.lean](SmallMachine315Price.lean) | Proves `Cycles 315`: a five-state priced automaton, found by exhaustive search, whose price never rises over two ticks and is at least the width, so every iterate of 315 stays below 2^(price of x + price of its image). Credits on 38 joint states of two scanner copies and the two automaton states. Tables are generated by `claude/automata/lean315/`. |
| [SmallMachine40374Price.lean](SmallMachine40374Price.lean) | Proves `Cycles 40374`: an 80-state priced automaton, found by a linear program over scanner copies and a run counter, whose price never rises under one tick and is at least the width, so every iterate of x stays below 2^(price of x). Credits on 355 joint states of the scanner and the two automaton states. Generated by `claude/review/checks/ghost-colours/lean/gen_price.py`. |
| [SmallMachine13815Price.lean](SmallMachine13815Price.lean) | Proves `Cycles 13815` the same way, with 258 automaton states and credits on 1,533 joint states. Same generator. |
| [SmallMachineDiagonal.lean](SmallMachineDiagonal.lean) | Defines Claude’s diagonal levels and the one-cell update for every scanner. |
| [SmallMachineDiagonalOrbit.lean](SmallMachineDiagonalOrbit.lean) | Locates every bit of every tick on its diagonal and derives eventual repetition from a bound on trimmed lengths. |
| [SmallMachineDiagonalBound.lean](SmallMachineDiagonalBound.lean) | Transfers a price bound on one parity of levels to a length bound on all levels. |
| [SmallMachineDiagonalCheck.lean](SmallMachineDiagonalCheck.lean) | Defines the finite checks on histories, the two bits entering a cut, price credits and word ends. |
| [SmallMachineDiagonalSound.lean](SmallMachineDiagonalSound.lean) | Proves language preservation, price comparison and a lower bound by length from the local checks. |
| [SmallMachineDiagonal40374.lean](SmallMachineDiagonal40374.lean) | Checks two entry steps and the 1,313-vertex weighted graph for odd levels. |
| [SmallMachineDiagonal13815.lean](SmallMachineDiagonal13815.lean) | Checks one entry step and the 1,434-vertex weighted graph for even levels. |
| [SmallMachineDiagonalPrice.lean](SmallMachineDiagonalPrice.lean) | Proves both cycle theorems from diagonal windows alone and handles the empty word. [Proof and replay](../notes/13815-40374-diagonal-price.md). |
| [SmallMachinePairCensus.lean](SmallMachinePairCensus.lean) | Removes 13815 and 40374 from the census, leaving 10 tables represented by 8 machines. [Proof note and replay](../notes/13815-40374-price.md). |
| [SmallMachine23649Family.lean](SmallMachine23649Family.lean) | Transfers eventual repetition to 11502 and 28940 and identifies the three affected tables. |
| [ScannerBoundary.lean](ScannerBoundary.lean) | Proves high-part projection, the low-block rule, escape transfer, driver recovery, exclusion of loops and necessary period growth for infinite chains of extensions. |
| [SmallMachine11286Boundary.lean](SmallMachine11286Boundary.lean) | Checks the seven tables and the [four extensions of the cycle through 138](../notes/11286-boundary-cycles.md#replay), including least periods 8 and 16 at one 20-bit cut. |
| [ScannerDuality.lean](ScannerDuality.lean) | Proves eventual merging, the bijection on periodic points, least periods and escape for finite binary scanners with deletion. |
| [ScannerDualityPairs.lean](ScannerDualityPairs.lean) | Uses the low-bit exclusions for 315 and 321 to prove the necessary shape of every periodic column by removing pairs of letters. |
| [ScannerDualityExchange.lean](ScannerDualityExchange.lean) | Classifies the allowed choices, proves the exact base-four length and counts the two-cycles of 315 and 321. |
| [SmallMachine315Arithmetic.lean](SmallMachine315Arithmetic.lean) | Derives the recurrence from the scanner and proves the rule for deleting a nonzero digit. |
| [SmallMachine315Digits.lean](SmallMachine315Digits.lean) | Proves the lengths, parities and digit extensions of both cycle words. |
| [SmallMachine315Rank.lean](SmallMachine315Rank.lean) | Checks all 2,048 transitions for the ten-bit rank and extends the inequalities to every input. |
| [SmallMachine315Projection.lean](SmallMachine315Projection.lean) | Bounds the number of marked visits, handles residue zero and projects periodic orbits. |
| [SmallMachine315Classification.lean](SmallMachine315Classification.lean) | Proves exactly one positive two-cycle per base-four length, the unique fixed point and all return times. |
| [SmallMachine315Words.lean](SmallMachine315Words.lean) | Defines the 212(012) repeated-block family and its alternating suffix. |
| [SmallMachine315Frames.lean](SmallMachine315Frames.lean) | Verifies the twelve transitions by recurrence in the repeat count, including parity and width. |
| [SmallMachine315Absorption.lean](SmallMachine315Absorption.lean) | Proves absorption, both width gains and the exact first cycle entry at tick $12h-2$ for $h>0$. |
| [SmallMachine315Cuts.lean](SmallMachine315Cuts.lean) | Identifies the high word and low blocks at the cuts and computes the initial width. |
| [SmallMachine315Memory.lean](SmallMachine315Memory.lean) | Synchronizes any finite low-first memory on two blocks and proves that equal states preserve upper marks. |
| [SmallMachine315Obstruction.lean](SmallMachine315Obstruction.lean) | Gives converging counterexamples to every width-bounded count and finite-memory binary mask for every fixed cycle allowance. |
| [SmallMachine321Arithmetic.lean](SmallMachine321Arithmetic.lean) | Derives the four equations from table 321 and proves uniqueness and preservation of positivity. |
| [SmallMachine321Runs.lean](SmallMachine321Runs.lean) | Tracks trailing zeros and proves contraction of the longest zero run. |
| [SmallMachine321Digits.lean](SmallMachine321Digits.lean) | Proves the digit swap and counts distinct representatives of two-cycles at each length. |
| [SmallMachine321Classification.lean](SmallMachine321Classification.lean) | Classifies all periodic points, proves the run and bit-length deadlines and checks the orbit of 16. |
| [SmallMachine321.lean](SmallMachine321.lean) | Transfers repetition to 19278 and 28922 and checks the census after 17169 and 321. |
| [SmallMachineZeroContraction.lean](SmallMachineZeroContraction.lean) | Proves strict contraction of nonempty zero runs on 25902 and 28350 directly from the scan rows. |
| [SmallMachineOnes.lean](SmallMachineOnes.lean) | Identifies finite words without zeros and checks the action on both parities of their lengths. |
| [SmallMachine25902Factors.lean](SmallMachine25902Factors.lean) | Recovers exact orbit identities for 10257 and 13377, including the low output bit. |
| [SmallMachineZeroClassification.lean](SmallMachineZeroClassification.lean) | Gives all fixed and periodic points, a deadline for each input and the worked example starting at 16. |
| [SmallMachineZeroRuns.lean](SmallMachineZeroRuns.lean) | Proves repetition for all four tables and checks the remaining 29 tables and 20 representatives. |
| [SmallMachine17262Arithmetic.lean](SmallMachine17262Arithmetic.lean) | Derives the tick equations and the condition on even bit positions. |
| [SmallMachine17262Descent.lean](SmallMachine17262Descent.lean) | Tracks the positions of zeros and bounds their total cost. |
| [SmallMachine17262Classification.lean](SmallMachine17262Classification.lean) | Proves the two-cycle classification and quadratic time bound. |
| [SmallMachine17262.lean](SmallMachine17262.lean) | Transfers repetition to 13173 and 25803 and checks the previous 26-table census. |
| [SmallMachineAlternatingTail.lean](SmallMachineAlternatingTail.lean) | On 14252 and 9450, proves that an $n$-bit input has an alternating tail covering the whole word by tick $n$ and repeats at ticks $n+1$ and $n+3$. |
| [SmallMachine10134.lean](SmallMachine10134.lean) | Checks the tile transitions against the raw scan, proves conservation of triples and a bound on gaps, and derives eventual repetition. |
| [SmallMachineTableCensus.lean](SmallMachineTableCensus.lean) | Transfers the bound to 2469 and 14235, proves repetition on all five tables and checks the 21 remaining tables and 16 representatives. |
| [SmallMachine13814Image.lean](SmallMachine13814Image.lean) | Characterizes the one-tick image by two forbidden binary patterns and proves the converse by constructing a predecessor. |
| [SmallMachine13814Invariant.lean](SmallMachine13814Invariant.lean) | Proves the stronger two-tick invariant, its sharp deadline and the marker above long zero runs. Checks the least six-cycle period. |
| [SmallMachine13814Block.lean](SmallMachine13814Block.lean) | Predicts the odd part modulo 32 after two ticks from the invariant. Tracks the high remainder through the block shift. |
| [SmallMachine13814Obstruction.lean](SmallMachine13814Obstruction.lean) | Proves that every iterate from 298 avoids the 13820 entry condition. |
| [SmallMachine13814Six.lean](SmallMachine13814Six.lean) | Proves by halving that zero is the only multiple of eight fixed by six ticks. Checks sharpness at 948. [Rebuild and check all five files](../notes/13814-invariant.md#scope-and-verification). |
| [SmallMachine13814Columns.lean](SmallMachine13814Columns.lean) | Reads the six scans side by side. Proves that peeling a block preserves exactly the remaining equations. |
| [SmallMachine13814Grammar.lean](SmallMachine13814Grammar.lean) | Computes the two finite tables in the kernel. Proves that three endings and two extensions generate every nontrivial six-tick return, up to rotation. |
| [SmallMachine13814Cycles.lean](SmallMachine13814Cycles.lean) | Connects the grammar to the integer tick. Proves the complete solution set, least periods, exact maximum widths and a 34-bit example. |
| [SmallMachine13814Counts.lean](SmallMachine13814Counts.lean) | Gives an executable list per width and proves its length, absence of duplicates, orientation and coverage. [Rebuild and enumerate](../notes/13814-six-cycles.md#verification). |
| [SmallMachine13814Window.lean](SmallMachine13814Window.lean) | Checks a rank for all 512 low windows, accounts for the discarded bit and proves the eight-tick bound after leaving one of 17 exceptions. |
| [SmallMachine13814First.lean](SmallMachine13814First.lean) | Identifies the exact two-cycle basin and proves the first permanent block arrives for every other seed by tick $\max(13,n-1)$. [Clean kernel replay](../notes/13814-first-sync.md#verification). |
| [SmallMachine13814Phase.lean](SmallMachine13814Phase.lean) | Defines the phase, remainder, clock and separate tests for an extension and an exact ending. |
| [SmallMachine13814Digits.lean](SmallMachine13814Digits.lean) | Proves the P, V and W identities with an arbitrary high part, and six-tick returns for all exact endings. |
| [SmallMachine13814Ranks.lean](SmallMachine13814Ranks.lean) | Six-bit labels for the 24,576 phase windows, [generated in Python](../experiments/SmallMachine13814Windows.py). |
| [SmallMachine13814Pruning.lean](SmallMachine13814Pruning.lean) | Checks both possible next bits against the scanner for every phase window and lifts the inequalities to arbitrary integers. |
| [SmallMachine13814Exit.lean](SmallMachine13814Exit.lean) | Shows how repeated ending residues force actual zero bits above the window. |
| [SmallMachine13814Wait.lean](SmallMachine13814Wait.lean) | Proves that the first extension or ending occurs within $n+32$ ticks from a remainder of width $n$. |
| [SmallMachine13814Prefix.lean](SmallMachine13814Prefix.lean) | Proves uniqueness at a fixed depth, persistence of each ordered block sequence and a lower bound on the integer carrying it. |
| [SmallMachine13814Periodicity.lean](SmallMachine13814Periodicity.lean) | Equates eventual periodicity with bounded block count, proves escape for unbounded depth and rules out all other cycles. [Kernel replay](../notes/13814-first-sync.md#verification). |
| [SmallMachine13814Barrier.lean](SmallMachine13814Barrier.lean) | Defines the first frozen zero, proves the wire equations and restricts the scanner states below it. |
| [SmallMachine13814Motion.lean](SmallMachine13814Motion.lean) | Proves the barrier moves one place outside exceptional jumps and gains at least five places per restored W. |
| [SmallMachine13814Defect.lean](SmallMachine13814Defect.lean) | Proves that ticks never raise the defect count, V removals lower it by one, W removals preserve it and exceptional jumps cost at least two. |
| [SmallMachine13814Streak.lean](SmallMachine13814Streak.lean) | Tracks the surviving free cells and rules out $b+6$ consecutive climbs of one kind from height $b$. |
| [SmallMachine13814Gap.lean](SmallMachine13814Gap.lean) | Compares the remainder with the repeating W pattern and derives the exact update once the gap is at most one. |
| [SmallMachine13814Frame.lean](SmallMachine13814Frame.lean) | Shares the eventual small-gap region and its signed update between the return proof and the M15 price checker. |
| [OELCoverage.lean](OELCoverage.lean) | Checks a submitted reader and signed transition graph on all guarded words of arbitrary length. Proves composition with an edge price inequality. |
| [OELCoverageIndex.lean](OELCoverageIndex.lean) | Proves that successful tree lookups supply the original one-tick checker’s list membership and credit obligations. |
| [OELGrouping.lean](OELGrouping.lean) | Composes exact moves and graph potentials over arbitrary paths. Proves an all-time growth bound and a forbidden-word criterion. Includes halving and synthetic controls. |
| [OELGroupingCycles.lean](OELGroupingCycles.lean) | Nonpositive closed walks are equivalent to integer vertex prices with an explicit finite transient. |
| [OELGroupingExclusions.lean](OELGroupingExclusions.lean) | Combines independently proved forbidden words using shared suffixes. Checks signed moves and prices and bounds width for all inputs and horizons. |
| [OELGroupingComposition.lean](OELGroupingComposition.lean) | Two synthetic restrictions jointly certify a sharp rate of 1/3. Includes a concrete halving check. [Replay and public 1494 control](../orbit-evolution-lab/experiments/groupings-composition/README.md). |
| [OELGroupingGuarded.lean](OELGroupingGuarded.lean) | Combines word restrictions at different starting widths. A last crossing transfers the checked rate to all initial widths. |
| [OELGroupingGuardPrefixes.lean](OELGroupingGuardPrefixes.lean) | Proves that a checked cover by leading bits rules out a width-change word on all sufficiently wide inputs for any fixed starting state of the 1494 scanner. |
| [OELGroupingGuardPrices.lean](OELGroupingGuardPrices.lean) | Checks the rates 1/4 and 3/13 and matching lower bounds for the word graphs. [Applications to records 52 and 1](../orbit-evolution-lab/experiments/groupings-guarded/README.md) |
| [OELGroupingIndexedPrices.lean](OELGroupingIndexedPrices.lean) | Uses indexed prefix witnesses to certify a price on every context in the original word graph. [Full graph](../orbit-evolution-lab/experiments/groupings-sixth/README.md) and [shared 1/6 theorem for 1494, 14031 and 18015](../orbit-evolution-lab/experiments/groupings-sixth/Complete.lean) |
| [OELGroupingJoint.lean](OELGroupingJoint.lean) | Requires a common integer witness per joint edge, lifts a factor’s price bound and proves a four-edge obstruction. [Four-reader 1494 proof](../orbit-evolution-lab/experiments/groupings-joint/RESULTS.md). |
| [OELGroupingMoves.lean](OELGroupingMoves.lean) | Verifies exact width changes at every input length when an empty final suffix forces the preceding output to be one. [Validation and replay](../orbit-evolution-lab/experiments/groupings-1494/VALIDATION.md). |
| [OELCoverage1494Data.lean](OELCoverage1494Data.lean) | The generated 80-row certificate and its kernel check for a one-tick restriction on 1494. |
| [OELCoverage1494.lean](OELCoverage1494.lean) | Identifies both binary prefixes and width independently. Proves the drop from `1110100` to `1011` and rejects missing or overtight edges. [Replay](../orbit-evolution-lab/milestones/M15-coverage.md#replay). |
| [M15Removal.lean](M15Removal.lean) | Excludes infinite chains with arbitrary finite waits, given a decreasing counter and a bounded measurement for the persistent blocks. |
| [M15Certificate.lean](M15Certificate.lean) | Checks the saved certificate from evolutionary presentation 0, proving `M15.NoInfiniteRemovals`. |
| [M15Price.lean](M15Price.lean) | Reduces the 13814 removal goal to a finite signed price inequality over every admissible frame. No prices supplied here. |
| [SmallMachine13814Drift.lean](SmallMachine13814Drift.lean) | Checks 120 states for equal signed heights at ticks 9 and 15 and lifts the result to arbitrary heights. |
| [SmallMachine13814Bound.lean](SmallMachine13814Bound.lean) | Proves eventual six-tick repetition and boundedness of the barrier at a fixed cut. |
| [SmallMachine13814Termination.lean](SmallMachine13814Termination.lean) | Uses a cut of minimum defect to prove eventual repetition for every natural seed and least period six outside the two-cycle basin. [Proof and clean replay](../notes/13814-termination.md). |
| [SmallMachine13814Census.lean](SmallMachine13814Census.lean) | Removes only 13814 from the previous census, leaving 13 tables represented by 11 machines. |
| [SmallMachine40338Phase.lean](SmallMachine40338Phase.lean) | Identifies 40338 with the 13814 scanner started in C. Proves $G(2y)=2G(y)+(y \bmod 2)$ and $G(2y+1)=2F(y)$, the two-phase system on residues 1 and 2 modulo 4, its base and block identities, the two-tick return maps and entry for every seed except 0 and 3. |
| [SmallMachine40338Wait.lean](SmallMachine40338Wait.lean) | Checks 128 window labels and proves that an extension or exact ending occurs within $n+13$ ticks from a remainder of width $n$. |
| [SmallMachine40338Prefix.lean](SmallMachine40338Prefix.lean) | Proves persistence of each word of three-bit blocks and that a seed with no four-tick return reaches every depth. |
| [SmallMachine40338Barrier.lean](SmallMachine40338Barrier.lean), [Motion](SmallMachine40338Motion.lean), [Defect](SmallMachine40338Defect.lean), [Gap](SmallMachine40338Gap.lean), [Streak](SmallMachine40338Streak.lean), [Drift](SmallMachine40338Drift.lean), [Bound](SmallMachine40338Bound.lean) | The seven 13814 modules of the same names with two phases, three-bit blocks, a six-cell reference word and a 24-state walk compared at ticks 8 and 4. |
| [SmallMachine40338Termination.lean](SmallMachine40338Termination.lean) | Proves that the tail of every orbit of 40338 repeats every four ticks. [Proof and replay](../notes/40338-termination.md). |
| [SmallMachine40338Classification.lean](SmallMachine40338Classification.lean) | Excludes two-tick returns and proves least period four for every seed except 0 and 3. |
| [SmallMachine40338Census.lean](SmallMachine40338Census.lean) | Removes 40338 from the census, leaving 12 tables represented by 10 machines. |
| [SmallMachine13820.lean](SmallMachine13820.lean) | Copies runs of ones and computes zero replacement and flush. |
| [SmallMachine13820Sparse.lean](SmallMachine13820Sparse.lean) | Proves closure in all three states and at most two zeros after the original width in ticks. |
| [SmallMachine13820Runs.lean](SmallMachine13820Runs.lean) | Gives exact counter transitions, including erasing and creating a zero. |
| [SmallMachine13820Boundary.lean](SmallMachine13820Boundary.lean) | Follows the first zero and bounds the increase in width per tick. |
| [SmallMachine13820Six.lean](SmallMachine13820Six.lean) | Proves the six-step translation, its exits and the return of a block of $6k$ ones. |
| [SmallMachine13820Cycles.lean](SmallMachine13820Cycles.lean) | Proves every seed reaches such a block and repeats. |
| [SmallMachineExtension1494.lean](SmallMachineExtension1494.lean) | [Three-bit test](../notes/1494-three-bits.md). Two extra bits fail. The all-width conclusion follows under a hypothesis refuted at width 36. |
| [SmallMachineExtension1494Cut.lean](SmallMachineExtension1494Cut.lean) | Equates the extension tests at several times with complete scanner outputs at one time. Gives the exact all-width criterion in terms of equality of functions. |
| [SmallMachineExtension1494Factors.lean](SmallMachineExtension1494Factors.lean) | Proves every suffix is a column and covers every fixed-length block using a set closed under two one-cell moves. |
| [SmallMachineExtension1494Powers.lean](SmallMachineExtension1494Powers.lean) | Repeated CBA and ACB agree on 0–3 and split on 5 for every positive repeat count and every common suffix. |
| [SmallMachineExtension1494Windows.lean](SmallMachineExtension1494Windows.lean) | [Local tests](../notes/1494-windows.md). Proves the prefix and middle reductions, the 18-letter example, the shifted power test and the ten-letter exception. Python checks the finite covers. |
| [SmallMachineExtension1494Endings.lean](SmallMachineExtension1494Endings.lean) | [Shared endings](../notes/1494-endings.md). A missed split forces a two-bit tie with one of two endings at the next width. Includes the reduction to last-mark spacing. |
| [SmallMachineExtension1494Before.lean](SmallMachineExtension1494Before.lean) | Recovers the distance to the preceding mark from an equal child prefix leaving bit 1. |
| [SmallMachineExtension1494Forbidden.lean](SmallMachineExtension1494Forbidden.lean) | Excludes CBBA everywhere and CBB at the end of any real column. |
| [SmallMachineExtension1494Mixed.lean](SmallMachineExtension1494Mixed.lean) | Handles the last disagreement between A and a mark using the forbidden words. |
| [SmallMachineExtension1494Spacing.lean](SmallMachineExtension1494Spacing.lean) | Different last-mark positions modulo three force an all-A common ending. Includes the 18-letter example. |
| [SmallMachineExtension1494GapExample.lean](SmallMachineExtension1494GapExample.lean) | The gap rule admits two-bit ties with arbitrarily long common B endings. The four-cell automaton excludes the second prefix from every real column. |
| [SmallMachineExtension1494NoShape.lean](SmallMachineExtension1494NoShape.lean) | Claude’s width-36 pair refutes the first-disagreement hypothesis. The inputs agree through two extra bits and split on the third. |
| [SmallMachineExtension1494NoEnding.lean](SmallMachineExtension1494NoEnding.lean) | Claude’s width-45 pair refutes the [boundary, ending and spacing conditions](../notes/1494-endings.md#the-width-45-counterexample). Three bits separate this pair too. |
| [SmallMachineExtension1494Finite.lean](SmallMachineExtension1494Finite.lean) | Checks three-bit sufficiency at every padded width through 16 without the hypothesis. This is a [separate memory-intensive replay](../notes/1494-three-bits.md#evidence-and-reproduction). |
| [SmallMachine14247.lean](SmallMachine14247.lean) | Equates the iterated gap rewrite with the orbit and checks the two known cycles. |
| [SmallMachine14247Oscillator.lean](SmallMachine14247Oscillator.lean) | Defines the deletion-free scanner G, proves the block rules and shows that odd inputs allow an independent five-bit cut after four ticks. |
| [SmallMachine14247Growth.lean](SmallMachine14247Growth.lean) | Kernel-checks a closed set of ten-scanner states and bounds growth by twelve cells every ten ticks. |
| [SmallMachine14247Periodic.lean](SmallMachine14247Periodic.lean) | Classifies all G-periodic words and proves least period four by tick $20n+1$ for every positive $n$-bit input. [Argument and replay](../notes/14247-oscillator.md). |
| [SmallMachine14247Image.lean](SmallMachine14247Image.lean) | Characterizes possible outputs and constructs preimages. |
| [SmallMachine14247Deadline.lean](SmallMachine14247Deadline.lean) | Proves closure of the two target cycles and the necessary lower bound of three on the additive constant. |
| [SmallMachine14247Boundary.lean](SmallMachine14247Boundary.lean) | Reduces the deadline to the remaining time from stacks generated by the original bits. Proves a conditional induction principle. |
| [SmallMachine14247Suffix.lean](SmallMachine14247Suffix.lean) | Identifies every suffix with the scanner list of a later iterate. Proves suffix closure and preservation of the last-m check under either bit extension. |
| [SmallMachine14247Combined.lean](SmallMachine14247Combined.lean) | Checks a 23-state counterexample to the combined test. Its last eight states are reachable, its last nine are impossible and its output first reaches a known cycle after 36 ticks. |
| [SmallMachine14247Images.lean](SmallMachine14247Images.lean) | Proves soundness of the binary tree check for the forward images of a whole interval. |
| [SmallMachine14247Window.lean](SmallMachine14247Window.lean) | Proves a general width estimate from the staggered starts, closure of a set of scanner lists and a bound on their outputs on zero. |
| [SmallMachine14247Cover.lean](SmallMachine14247Cover.lean) | Verifies that the comparison of two trees checks the actual scanner step, including the optional start of a new copy. |
| [SmallMachine14247Stacks.lean](SmallMachine14247Stacks.lean) | Constructs candidate trees for 21 and 22 starts, both successors and 20 zero columns. |
| [SmallMachine14247Contraction.lean](SmallMachine14247Contraction.lean) | Checks a one-bit loss in 21 ticks and a two-bit loss in 22 ticks. Witnesses rule out shorter intervals. |
| [SmallMachine14247Termination.lean](SmallMachine14247Termination.lean) | Proves entry by tick $2n+3+18\lfloor\max(n-23,0)/2\rfloor$ and classifies all periodic words and their least periods. [Proof and replay](../notes/14247-termination.md). |
| [SmallMachineConservationAverage.lean](../mathlib/SmallMachineConservationAverage.lean) | Proves the uniform averaging identities and the padding bound for binary frames. |
| [SmallMachine1494Ladder.lean](SmallMachine1494Ladder.lean) | Three [finite ladder steps](../notes/1494-ladder-rank.md) rule out strict descent using 20 high bits and 39 column states jointly. A separate family excludes any fixed low suffix alone. |
| [SmallMachine1494LateColumns.lean](SmallMachine1494LateColumns.lean) | For every fixed delay after consuming the input, normalized column lengths tend to infinity along the seeds $2^n$. Supports the [cycle obstruction](../notes/1494-cycle-prices.md). |
| [SmallMachine1494Psi.lean](SmallMachine1494Psi.lean) | Proves Claude’s [word reformulation](../notes/1494-word-stays.md) for 1494, including bounded word length exactly when the represented row eventually repeats. |
| [SmallMachine1494Top.lean](SmallMachine1494Top.lean) | Proves that a nonzero row gains one bit or loses two in one tick. |
| [SmallMachine1494Prefix.lean](SmallMachine1494Prefix.lean) | Reads each earlier row above a fixed column from the corresponding prefix of scanner states. |
| [SmallMachine1494Pattern.lean](SmallMachine1494Pattern.lean) | Characterizes following Q by the running maximum of the absolute top position. |
| [SmallMachine1494Reserve.lean](SmallMachine1494Reserve.lean) | Proves cycle and reserve constraints, the need for 25 distinct reserve values, the 127-move obstruction and an exact criterion for variable horizons. |
| [SmallMachine1494TopPrices.lean](SmallMachine1494TopPrices.lean) | Rules out every nonincreasing price with finite sublevel sets that ignores the entire 62nd–74th bit band from the high end, even above a fixed width cutoff. |
| [SmallMachine1494LateRecord.lean](SmallMachine1494LateRecord.lean) | [Refutes the 212-tick price](../notes/1494-cycle-search.md#the-212-tick-hypothesis-is-false). A second input reaches its all-time maximum of 73 bits at tick 384, excluding all shorter fixed windows. |
| [SmallMachine1494RawRecord.lean](SmallMachine1494RawRecord.lean) | With $k$ low zeros, width at tick $i\le k$ is $k-i$ plus the raw width. |
| [SmallMachine1494Loop.lean](SmallMachine1494Loop.lean) | Every scanner tuple on a loop is reachable from a list of initial states. |
| [SmallMachine1494Replay.lean](SmallMachine1494Replay.lean) | [Replays wide windows](../notes/1494-record-tree.md#removing-the-shift-exactly) on padded inputs. All fixed peak horizons fail iff each positive time has a compensated raw record. |
| [SmallMachine1494RecordTree.lean](SmallMachine1494RecordTree.lean) | [Finite test at each depth](../notes/1494-record-tree.md#the-finite-test). One empty level implies universal eventual cycling. A level-ten node has no child. |
| [SmallMachine1494RawExample.lean](SmallMachine1494RawExample.lean) | Checks a width record at tick 505 and nonempty levels through 505. |
| [SmallMachine1494RecordBlocks.lean](SmallMachine1494RecordBlocks.lean) | [Repeated high bits in a record](../notes/1494-record-tree.md#why-a-fixed-repeated-ending-fails) are bounded in terms of block length and position. |
| [SmallMachine1494Productive.lean](SmallMachine1494Productive.lean) | [Local extension](../notes/1494-productive.md#a-smaller-proof-obligation) on an arbitrary class containing B is equivalent to failure of every fixed peak horizon. |
| [SmallMachine1494Phase.lean](SmallMachine1494Phase.lean) | [Exact child test](../notes/1494-productive.md#a-complete-one-step-test). Every third depth extends. A depth-15 node has no grandchild and excludes selection by phase signature. |
| [SmallMachine1494RegularNode.lean](SmallMachine1494RegularNode.lean) | Deterministic readers accepting only nodes must bound every prefix deficit. Every useful loop has length divisible by three. |
| [SmallMachine1494RecordBand.lean](SmallMachine1494RecordBand.lean) | Kernel check excluding prefix deficits bounded by three at depths 21 and higher. |
| [SmallMachine1494Branch.lean](SmallMachine1494Branch.lean) | [Branch restriction](../notes/1494-bounded-templates.md). Appended digits cannot eventually repeat periodically. No finite label can determine both the parent label and the appended digit. |
| [SmallMachine1494Substitution.lean](SmallMachine1494Substitution.lean) | [One substitution round per child](../notes/1494-substitutions.md#one-round-per-extension) forces eventual periodicity of the appended bits and cannot work. |
| [SmallMachine1494Inflation.lean](SmallMachine1494Inflation.lean) | [Blank-preserving inflation](../notes/1494-substitutions.md#scaling-up-several-levels-at-once) fails on the first three scaled words for every scale at least two. |
| [SmallMachine1494Stream.lean](SmallMachine1494Stream.lean) | [Recursive stream test](../notes/1494-substitutions.md#generate-the-bits-recover-the-words). The bits determine a unique branch if they pass at every row. Two decoded rows cannot agree on a common tail. |
| [SmallMachine1494StreamExample.lean](SmallMachine1494StreamExample.lean) | [Eight-letter example](../notes/1494-substitutions.md#the-candidate-rejected-at-digit-559). Ten substitution rounds force an impossible repeated block in a 559-digit prefix. |
| [SmallMachine1494Recurrent.lean](SmallMachine1494Recurrent.lean) | If prefixes return arbitrarily late, row j contains [arbitrarily late runs of j zeros](../notes/1494-context-rules.md#why-the-rows-must-separate). |
| [SmallMachine1494Separation.lean](SmallMachine1494Separation.lean) | For a uniformly recurrent terminal word, any two distinct rows have a finite bound on the lengths of their common blocks, even at unrelated offsets. |
| [SmallMachine1494Primitive.lean](SmallMachine1494Primitive.lean) | Derives uniform recurrence and row separation for coded seed iterates with a common return to the seed letter, including primitive substitutions. |
| [SmallMachine1494VariableExample.lean](SmallMachine1494VariableExample.lean) | Two substitutions with different image lengths give the [same impossible 520 digits](../notes/1494-context-rules.md#why-520-digits-can-be-misleading). |
| [SmallMachine1494NeighborExample.lean](SmallMachine1494NeighborExample.lean) | Two neighbor rules append fixed blocks after round two. Their candidates violate the repetition bound at 520 and 481 digits. |
| [SmallMachine1494BlockCode.lean](SmallMachine1494BlockCode.lean) | [One-sided conjugacy](../notes/1494-row-conjugacy.md#what-counts-as-the-same-system) by finite-window codes on orbit closures. |
| [SmallMachine1494TwoSided.lean](SmallMachine1494TwoSided.lean) | Lifts the codes to bi-infinite sequences and extends each recurrent generating row to a two-sided point. |
| [SmallMachine1494FirstReset.lean](SmallMachine1494FirstReset.lean) | The [first exceptional reset](../notes/1494-row-conjugacy.md#how-the-inverse-works) in row 1 is guaranteed at positions 8 and 9 by a finite check through depth 12. |
| [SmallMachine1494WindowCost.lean](SmallMachine1494WindowCost.lean) | Any local rule taking row j into a fixed row's orbit closure needs at least j−K bits of anticipation. Assumes uniform recurrence of the outer row. |
| [SmallMachine1494Conjugacy.lean](SmallMachine1494Conjugacy.lean) | Under uniform recurrence, [all row systems are conjugate](../notes/1494-row-conjugacy.md) despite their disjoint languages of sufficiently long words. Gives the two-sided window bound too. |
| [SmallMachine1494Peel.lean](SmallMachine1494Peel.lean) | The conjugacy retains the initial bit. [The decoder that drops it](../notes/1494-row-conjugacy.md#what-the-usual-decoder-loses) identifies two points in each one-sided row closure. |
| [SmallMachine1494FixedClock.lean](SmallMachine1494FixedClock.lean) | Shows why bounded adaptive horizons imply a fixed horizon, why unrestricted existence is equivalent to cycling, and why the fixed horizon must be at least 212. |
| [SmallMachine1494ClockFailure.lean](SmallMachine1494ClockFailure.lean) | Kernel replay of the [evolved price](../notes/1494-cycle-search.md) rising on the very first tick of a 151-bit test input. |
| [SmallMachine1494Stay.lean](SmallMachine1494Stay.lean) | Verifies the 21 waits of Q and transfers real stays to words satisfying the gap rule. |
| [SmallMachine1494Sandwich.lean](SmallMachine1494Sandwich.lean) | Transfers long stays back to real rows and proves [equivalence of the two linear bounds](../notes/1494-word-stays.md#the-bounds-and-their-time-origin). |
| [SmallMachine1494QPrice.lean](SmallMachine1494QPrice.lean) | Checks a complete period of Q and bounds the duration by $18P(w)+19$ for any natural-valued price that drops on such periods. |
| [SmallMachine1494PriceBarrier.lean](SmallMachine1494PriceBarrier.lean) | [Two words](../notes/1494-prices.md) preclude every additive integer price bounded below on rule words that uses triples, the scanner bit and the exact gap. Covers phase-dependent descent. |
| [SmallMachine1494LongPeriod.lean](SmallMachine1494LongPeriod.lean) | For every width from 35 onward, a shift of 13576 gives a real input completing a period of Q. |
| [SmallMachine1494MaxPrices.lean](SmallMachine1494MaxPrices.lean) | [Maxima of two and three prices](../notes/1494-max-prices.md) fit every finite sample with an adjustable cutoff. No bounded-below integer score of length alone works uniformly. |
| [SmallMachine1494Gap.lean](SmallMachine1494Gap.lean) | Proves Claude’s gap rule for the column of 1494. The positions of the non-A letters and the first such letter determine the entire column. |
| [SmallMachine1494Strip.lean](SmallMachine1494Strip.lean) | Checks all transitions of a four-cell strip against the base-six table and verifies integer weights for a 29-state automaton plus a rejecting state. |
| [SmallMachine1494Boundary.lean](SmallMachine1494Boundary.lean) | Splits the actual moving boundary into a four-cell prefix and one of four possible three-letter endings. |
| [SmallMachine1494BoundaryControl.lean](SmallMachine1494BoundaryControl.lean) | Checks the period of D’s cut 27 and derives uniqueness from a rank certificate and its phase-zero check. |
| [SmallMachine1494BoundaryFork.lean](SmallMachine1494BoundaryFork.lean) | Uses C16 and C28 to rule out all stationary universal 17-cell bottom tests, even with an absolute clock. |
| [SmallMachine1494BoundaryInvariant.lean](SmallMachine1494BoundaryInvariant.lean) | Equates the 48-tick safety question with backward induction on periodic columns and reconstructs integer completions. |
| [SmallMachine1494BoundaryLayers.lean](SmallMachine1494BoundaryLayers.lean) | Characterizes the least table forced at each exact height and proves the layered obstruction and inclusion tests. |
| [SmallMachine1494BoundaryLocal.lean](SmallMachine1494BoundaryLocal.lean) | Proves saturation, minimality, obstruction and completeness for fixed tables of local observations. |
| [SmallMachine1494BoundaryProjection.lean](SmallMachine1494BoundaryProjection.lean) | Proves block consistency, lifting and refinement. Isolates the 20-bit walk membership premise and proves the stationary lower bound through 16 bits outright. |
| [SmallMachine1494BoundaryRanks.lean](SmallMachine1494BoundaryRanks.lean) | Proves that signed ranks checked on the strip edges bound every completion at every height. |
| [SmallMachine1494BoundaryReplay.lean](SmallMachine1494BoundaryReplay.lean) | Replays the 72-tick false positive and excludes every match to B through height 96. |
| [SmallMachine1494BoundaryWitness.lean](SmallMachine1494BoundaryWitness.lean) | Checks the common upper integers of C02 and D and proves that any common return time must be divisible by 48. |
| [SmallMachine1494Swap.lean](SmallMachine1494Swap.lean) | Formalizes Claude’s four maximal runs a, aa, ab, aba and excludes four consecutive disagreements, including across the cyclic seam. |
| [SmallMachine1494SwapDepth.lean](SmallMachine1494SwapDepth.lean) | Proves that legal bottoms need at least four lower levels and that only ab can start a run at depth four. |
| [SmallMachine1494SwapExamples.lean](SmallMachine1494SwapExamples.lean) | Realizes each pattern with two unrestricted lower columns and in a finite window on a pair of integer trajectories. |
| [SmallMachine1494SwapOrbit.lean](SmallMachine1494SwapOrbit.lean) | Applies the classification to the highest offending position of any longer cycle under B. Checks D at lag 24 and cut 27. |
| [SmallMachine1494Propagation.lean](SmallMachine1494Propagation.lean) | Derives Claude’s bit rule and proves that a newly differing tick forces another below it. Handles the two ways a pair of flips can interact. |
| [SmallMachine1494Resolution.lean](SmallMachine1494Resolution.lean) | Proves the soundness of a binary resolution checker with bit masks for clauses. |
| [SmallMachine1494WindowSource.lean](SmallMachine1494WindowSource.lean) | Proves that two narrow tracks in a rectangle would satisfy every source clause used by the checker. |
| [SmallMachine1494WindowTrace.lean](SmallMachine1494WindowTrace.lean) | Contains untrusted hints for the two local contradictions, generated by [the proof script](../experiments/SmallMachine1494WindowProof.py). |
| [SmallMachine1494Window.lean](SmallMachine1494Window.lean) | Kernel-checks the maximum of five further rows at two ticks and seven at three ticks, with examples in the local rectangles. |
| [SmallMachine1494WindowOrbit.lean](SmallMachine1494WindowOrbit.lean) | Transfers the bounds to actual cycles, including the seam. Covers hypothetical deep disagreements under B and checks the phases on D. |
| [SmallMachine1494RightWall.lean](SmallMachine1494RightWall.lean) | Checks the inverse scanner. A zero emission resets the state, so a high difference beside an agreeing tick forces a run of ones and distinct phases of 100. |
| [SmallMachine1494RightPhase.lean](SmallMachine1494RightPhase.lean) | Follows the phases back K ticks to bound the height of a difference at the last of K interior ticks by 2K+4 above a common cut. |
| [SmallMachine1494RightBand.lean](SmallMachine1494RightBand.lean) | Proves the fixed-interval bound K²+6K, the bound on a single drop and the periodic profile spread bound (g−1)(g+5). |
| [SmallMachine1494RightOrbit.lean](SmallMachine1494RightOrbit.lean) | Applies the bounds to periodic 1494 trajectories. Checks D’s true spread of 16 and the conditional bound 2,491 for a 96-cycle at lag 48. |
| [SmallMachine1494Merging.lean](SmallMachine1494Merging.lean) | Proves the [merging theorem](../notes/1494-merging.md), the strict saving at every width from 16 onward, equality of the future for any common high input, and the bound on periodic rows confined to a given width. |
| [SmallMachine1494Endings.lean](SmallMachine1494Endings.lean) | Splits a column at arbitrary strip width and kernel-checks the 291 distinct padded endings for fourteen letters. |
| [SmallMachine1494Strip15Scan.lean](SmallMachine1494Strip15Scan.lean) | Relates each row of a strip to the column operations and proves the gap-clock simulation. |
| [SmallMachine1494Strip15Graph.lean](SmallMachine1494Strip15Graph.lean) | Generates the subset graph and checks its coverage and weight inequalities independently. Lake precompiles these routines. |
| [SmallMachine1494Strip15Table.lean](SmallMachine1494Strip15Table.lean) | Derives all 32,768 three-way transitions from the 1494 scanner and defines the replay. |
| [SmallMachine1494Strip15Paths.lean](SmallMachine1494Strip15Paths.lean) | Counts paths that end at or above the minimum positive weight. |
| [SmallMachine1494Strip15Sound.lean](SmallMachine1494Strip15Sound.lean) | Proves that passing the checker suffices for the prefix estimate. |
| [SmallMachine1494Strip15Eval.lean](SmallMachine1494Strip15Eval.lean) | Rebuilds and verifies the graph of 3,529,203 live nodes in one slow `native_decide`. |
| [SmallMachine1494Merging15.lean](SmallMachine1494Merging15.lean) | Converts the prefix and ending estimates to all-width bounds and compares them with four cells and input counting. |
| [SmallMachine1494MergingBound.lean](SmallMachine1494MergingBound.lean) | Combines the checked graph and endings for the [improved merging theorem](../notes/1494-merging.md#replaying-the-fifteen-cell-proof). Run `lake build --wfail SmallMachine1494MergingBound`. |
| [SmallMachineConservationReader.lean](../mathlib/SmallMachineConservationReader.lean) | Defines bit-preserving scanners and real-weighted readers. Bounds the difference between frame and canonical prices. |
| [SmallMachineConservationMean.lean](../mathlib/SmallMachineConservationMean.lean) | Proves Claude’s S1, a bound on the absolute value of the mean one-tick price change. |
| [SmallMachineConservationGraph.lean](../mathlib/SmallMachineConservationGraph.lean) | Proves the graph conservation lemma for finite binary graphs by two vertex potentials. |
| [SmallMachineConservationProduct.lean](../mathlib/SmallMachineConservationProduct.lean) | Relates graph costs to canonical prices, including the deleted first bit and both word ends. |
| [SmallMachineConservationCycles.lean](../mathlib/SmallMachineConservationCycles.lean) | Proves Claude’s S2 for nonincreasing and nondecreasing readers, including the edge equalities for nonincreasing prices. |
| [SmallMachineConservation.lean](../mathlib/SmallMachineConservation.lean) | Specializes S1 and S2 to the [seven remaining representatives](SmallMachine14247Census.lean). [Proof guide and replay](../notes/scanner-conservation.md). |
| [SmallMachineConservationClimb.lean](../mathlib/SmallMachineConservationClimb.lean) | Proves Claude’s climbing-pair criterion, including the slope bound and cancellation of end charges. |
| [SmallMachineConservationOneState.lean](../mathlib/SmallMachineConservationOneState.lean) | Excludes every one-state reader with a nonincreasing price bounding width up to an additive constant on 1494 and on 14031. |
| [SmallMachine14247Census.lean](SmallMachine14247Census.lean) | Removes 14247 after the two priced automata. Checks the nine remaining codes, their seven representatives and agreement with the parity test in [the original audit](SmallMachineMethodAudit.lean). |
| [SmallMachine14247Finite.lean](SmallMachine14247Finite.lean) | Checks the deadline separately at widths 0 through 24 in the kernel and proves optimality on this range. |
| [SmallMachine14247Split.lean](SmallMachine14247Split.lean) | Two full-width seeds rule out independent tests of the high and low parts at tick 22 and of the first 22 and last two scanner states at width 24. [Worked example](../notes/14247-deadline.md#one-split-after-22-ticks). |
| [SmallMachineRunCensus.lean](SmallMachineRunCensus.lean) | Records the census after the 23649 and 13820 proofs. |
| [SmallMachine40554.lean](SmallMachine40554.lean) | Changes the starting state of 13820 using a low one and proves the entry and run equations for 40554. |
| [SmallMachine40554Entry.lean](SmallMachine40554Entry.lean) | Every orbit reaches zero or a single zero between an even low run of ones and an odd high run. |
| [SmallMachine40554Return.lean](SmallMachine40554Return.lean) | Proves a return in one to seven ticks preserving the corrected number of ones. |
| [SmallMachine40554Cycles.lean](SmallMachine40554Cycles.lean) | Deduces eventual repetition from arbitrarily late visits to a bounded set. |
| [SmallMachineReturnCensus.lean](SmallMachineReturnCensus.lean) | Combines the 315 price and cycle list, transfers repetition to 28706 and incorporates 40554. Checks the earlier census of 14 tables and 12 representatives. |
| [SmallMachine17169Cert.lean](SmallMachine17169Cert.lean) | Checks the 239-state credit certificate and proves eventual repetition. |
| [SmallMachine17169Arithmetic.lean](SmallMachine17169Arithmetic.lean) | Derives the scalar recurrence and proves that it uniquely defines machine 17169. |
| [SmallMachine17169.lean](SmallMachine17169.lean) | Proves the exact weighted classification, orbit bound, arithmetic repetition theorem and transfer to 5022 and 28935. |
| [SmallMachine17169DFA.lean](SmallMachine17169DFA.lean) | Reads an arbitrary natural number low bit first. |
| [SmallMachine17169Tight.lean](SmallMachine17169Tight.lean) | Shows that score equality forces equality at the initial credit, on each transition and at the ending. |
| [SmallMachine17169First.lean](SmallMachine17169First.lean) | Checks the 38-state reader against the 239 credit states. |
| [SmallMachine17169Last.lean](SmallMachine17169Last.lean) | Verifies the nine-state upper bound and exhibits all seven survivors. |
| [SmallMachine17169Cascade.lean](SmallMachine17169Cascade.lean) | Feeds one bit through the readers and proves that an accepting continuation survives the step. |
| [SmallMachine17169Chain.lean](SmallMachine17169Chain.lean) | Proves that equal endpoint scores imply acceptance by all eleven readers. |
| [SmallMachine17169Replay.lean](SmallMachine17169Replay.lean) | Checks both bits and the empty suffix, then proves inclusion for inputs of any width. |
| [SmallMachine17169Table.lean](SmallMachine17169Table.lean) | Checks 9,890 rows in 39 blocks using `decide +kernel`. |
| [SmallMachine17169Eval.lean](SmallMachine17169Eval.lean) | Checks the initial state and applies the simulation to the full chain. |
| [SmallMachine17169Cycles.lean](SmallMachine17169Cycles.lean) | Derives cycle entry and the exact periods from the bound, and shows why ten comparisons fail. |
| [SmallMachine17169Time.lean](SmallMachine17169Time.lean) | Bounds the score at tick two by six times the input width plus twelve. |
| [SmallMachine17169Classification.lean](SmallMachine17169Classification.lean) | Proves the exact survivor set, the two-cycle classification and a linear deadline, including for the scalar recurrence. |
| [SmallMachineMethodAudit.lean](SmallMachineMethodAudit.lean) | Checks parity, injectivity, Gray masks, column and prefix hypotheses, and consequences of surjectivity or nondecreasing width. |
| [SmallMachineOrbitAudit.lean](SmallMachineOrbitAudit.lean) | Proves least periods for 24 seeds and rules out strict descent above 1 and uniform growth at specified cutoffs. |
| [SmallMachineExpansionAudit.lean](SmallMachineExpansionAudit.lean) | Gives counterexamples to each of the 36 growth comparisons through tick 8 for every representative. |

## Check the Lean proofs

Use Lean 4.29.0 and its bundled `Std` library. Under elan, the `lean-toolchain` file at the repository root selects that version for a plain `lean` command run inside the repository. From the repository root, compile in dependency order into a temporary directory.

```sh
(
  set -e
  build_dir=$(mktemp -d)
  trap 'rm -rf -- "$build_dir"' EXIT
  export LEAN_PATH="$build_dir"
  cd lean

  for module in \
    BooleanStreams BooleanIncrement BooleanShifts BooleanCollatz BooleanParity \
    BooleanSmall BooleanTraceMemory BooleanBlocks BooleanExtensions BooleanRegeneration \
    SmallMachineSlow SmallMachineInjective SmallMachinePump SmallMachinePumpCases \
    SmallMachineGrowth SmallMachineGrowthCases SmallMachineRegular SmallMachineRegularCases \
    SmallMachine1494Gap SmallMachine1494Strip SmallMachine1494Boundary SmallMachine1494Merging \
    SmallMachinePrefix SmallMachineSweep SmallMachineDivergence SmallMachineRemainder \
    SmallMachine20358Cut SmallMachine20358Finite SmallMachine20358Words SmallMachine20358Sibling SmallMachine20358NoTwo \
    SmallMachine1611Table SmallMachine1611Window SmallMachine1611 \
    SmallMachineBound SmallMachineCost SmallMachineCostCases SmallMachineCredit \
    SmallMachine1494Psi SmallMachine1494Top SmallMachine1494Prefix SmallMachine1494Pattern \
    SmallMachine1494Reserve SmallMachine1494TopPrices SmallMachine1494Ladder SmallMachine1494FixedClock SmallMachine1494ClockFailure SmallMachine1494LateRecord \
    SmallMachine1494RawRecord SmallMachine1494Loop SmallMachine1494Replay \
    SmallMachine1494RecordTree SmallMachine1494RawExample SmallMachine1494RecordBlocks \
    SmallMachine1494Productive SmallMachine1494Phase SmallMachine1494RegularNode \
    SmallMachine1494RecordBand SmallMachine1494Branch \
    SmallMachine1494Substitution SmallMachine1494Inflation \
    SmallMachine1494Stream SmallMachine1494StreamExample \
    SmallMachine1494Recurrent SmallMachine1494Separation SmallMachine1494Primitive \
    SmallMachine1494VariableExample SmallMachine1494NeighborExample \
    SmallMachine1494BlockCode SmallMachine1494TwoSided SmallMachine1494FirstReset \
    SmallMachine1494WindowCost SmallMachine1494Conjugacy SmallMachine1494Peel \
    SmallMachine1494Stay SmallMachine1494Sandwich \
    SmallMachine1494QPrice SmallMachine1494PriceBarrier \
    SmallMachine1494LongPeriod SmallMachine1494MaxPrices \
    SmallMachineCreditCases SmallMachineColumn SmallMachineCycling SmallMachineWindows \
    SmallMachineExtension1494 \
    SmallMachinePermutation SmallMachineWideCycles \
    SmallMachineGrayRule SmallMachineGray SmallMachineFactors SmallMachineFamilies \
    SmallMachine23649 SmallMachine23649Family \
    SmallMachine315Price SmallMachine315Arithmetic SmallMachine315Digits SmallMachine315Rank SmallMachine315Projection SmallMachine315Classification \
    SmallMachine315Words SmallMachine315Frames SmallMachine315Absorption \
    SmallMachine315Cuts SmallMachine315Memory SmallMachine315Obstruction \
    SmallMachine321Arithmetic SmallMachine321Runs SmallMachine321Digits SmallMachine321Classification SmallMachine321 \
    SmallMachineZeroContraction SmallMachineOnes SmallMachine25902Factors SmallMachineZeroClassification SmallMachineZeroRuns \
    SmallMachine17262Arithmetic SmallMachine17262Descent SmallMachine17262Classification SmallMachine17262 \
    SmallMachineAlternatingTail SmallMachine10134 SmallMachineTableCensus \
    SmallMachine13820 SmallMachine13820Sparse SmallMachine13820Runs SmallMachine13820Boundary \
    SmallMachine13820Six SmallMachine13820Cycles SmallMachine14247 SmallMachine14247Image SmallMachineRunCensus \
    SmallMachine14247Oscillator SmallMachine14247Growth SmallMachine14247Periodic \
    SmallMachine14247Deadline SmallMachine14247Boundary SmallMachine14247Suffix SmallMachine14247Combined \
    SmallMachine14247Window SmallMachine14247Cover SmallMachine14247Stacks SmallMachine14247Contraction \
    SmallMachine14247Images SmallMachine14247Finite SmallMachine14247Split SmallMachine14247Termination \
    SmallMachine40554 SmallMachine40554Entry SmallMachine40554Return SmallMachine40554Cycles SmallMachineReturnCensus \
    SmallMachine13814Image SmallMachine13814Invariant SmallMachine13814Block SmallMachine13814Obstruction SmallMachine13814Six \
    SmallMachine13814Columns SmallMachine13814Grammar SmallMachine13814Cycles SmallMachine13814Counts \
    SmallMachine13814Window SmallMachine13814First SmallMachine13814Phase SmallMachine13814Digits \
    SmallMachine13814Ranks SmallMachine13814Pruning SmallMachine13814Exit SmallMachine13814Wait \
    SmallMachine13814Prefix SmallMachine13814Periodicity SmallMachine13814Barrier SmallMachine13814Motion \
    SmallMachine13814Defect SmallMachine13814Streak SmallMachine13814Gap SmallMachine13814Frame SmallMachine13814Drift \
    SmallMachine13814Bound SmallMachine13814Termination SmallMachine13814Census \
    SmallMachine40338Phase SmallMachine40338Wait SmallMachine40338Prefix \
    SmallMachine40338Barrier SmallMachine40338Motion SmallMachine40338Defect \
    SmallMachine40338Gap SmallMachine40338Streak SmallMachine40338Drift \
    SmallMachine40338Bound SmallMachine40338Termination SmallMachine40338Classification SmallMachine40338Census \
    SmallMachine40374Price SmallMachine13815Price SmallMachinePairCensus \
    SmallMachineDiagonal SmallMachineDiagonalOrbit SmallMachineDiagonalBound SmallMachineDiagonalCheck \
    SmallMachineDiagonalSound SmallMachineDiagonal40374 SmallMachineDiagonal13815 SmallMachineDiagonalPrice \
    SmallMachineParents SmallMachineCopyRaw SmallMachine1494LateColumns SmallMachineToy SmallMachineToyMinimal \
    SmallMachineExtension1494Cut SmallMachineExtension1494Factors SmallMachineExtension1494Powers SmallMachineExtension1494Windows \
    SmallMachineExtension1494Before SmallMachineExtension1494Forbidden SmallMachineExtension1494Mixed \
    SmallMachineExtension1494Spacing SmallMachineExtension1494Endings SmallMachineExtension1494GapExample \
    SmallMachineExtension1494NoShape SmallMachineExtension1494NoEnding \
    SmallMachineFive SmallMachineFiveArithmetic SmallMachineSwitch \
    SmallMachineColumns SmallMachineDecision SmallMachineLift SmallMachineLiftWidth \
    SmallMachineCert SmallMachineShort \
    SmallMachineU SmallMachineUCell SmallMachineUFront SmallMachineUSparse \
    SmallMachinePairCarry SmallMachineReturns SmallMachineZero \
    SmallMachineTail SmallMachineFiveSamples SmallMachineApproach SmallMachineWindowOdds \
    SmallMachineLoopCheck SmallMachineLoopData SmallMachineLoopCover \
    SmallMachineLaunch SmallMachineBurst SmallMachineRecursive SmallMachineProgram \
    SmallMachinePlace SmallMachineIsolated \
    SmallMachineAlternating SmallMachineGuard SmallMachineSpacing SmallMachineStream \
    SmallMachineLongOdd SmallMachineAfter SmallMachinePrelude SmallMachineSurplus SmallMachineEndpoints \
    SmallMachineRepay SmallMachineClosed SmallMachineSix SmallMachineReserve \
    SmallMachineMinimize SmallMachineMinimizeEven SmallMachineHome \
    SmallMachinePhase SmallMachineFirst SmallMachineOriginal \
    SmallMachineShared SmallMachineSharedLoop SmallMachineSharedSeries \
    SmallMachineTrap SmallMachineDelayed SmallMachineThin \
    SmallMachineSingle SmallMachineSingleOdd SmallMachineSingleTime \
    SmallMachineSingleStart SmallMachineSingleFamily SmallMachineSingleLift SmallMachineSingleSix \
    SmallMachineReturnDigits SmallMachineReturnFork SmallMachineReturnSieve \
    SmallMachineReturnEven SmallMachineReturnWord SmallMachineReturnExamples \
    SmallMachineTop SmallMachineOddBudget SmallMachinePowerOrder SmallMachineForkOrder \
    SmallMachineBranch SmallMachineClean \
    SmallMachineAffineCycle SmallMachineOrdinaryBound SmallMachineAffineExample SmallMachineInjection \
    SmallMachineDecode SmallMachineHighPhase SmallMachineTwoLoops SmallMachineSplit \
    SmallMachineLoopCode SmallMachineLoopBudget \
    SmallMachineLookahead SmallMachineInverse SmallMachineMerge SmallMachineSilent \
    SmallMachineSilentCharge SmallMachineForkCost SmallMachineSparseFork \
    SmallMachineLaunch133 SmallMachineOverdraft SmallMachineReverse \
    SmallMachineUConvergence SmallMachineUDeadline SmallMachineUMersenne SmallMachineUComparison \
    SmallMachineUImage SmallMachineUImageUpper SmallMachineUImageLower SmallMachineUImageWords \
    CollatzDescent CollatzGrayGaps CollatzRunDescent CollatzBlockHandoff \
    CollatzBlockHandoffBudget CollatzBucketBounds CollatzCoalescence \
    CollatzMersenneReentry CollatzNineOddCircuit CollatzReentryCofactor CollatzReentryWitness \
    CollatzReentryDensity CollatzDensityWindows CollatzDensityDiscrepancy CollatzDensityQuartet CollatzDensityGuards \
    CollatzCoefficient CollatzDigitEnvelope BooleanExhaustion BooleanExhaustionWords CollatzGrowingCompanions CollatzMergerSignature CollatzOddMersenneBasics \
    CollatzControlInverse CollatzControlOrder CollatzPrefixControl CollatzControlSymmetry CollatzDelayedControl \
    CollatzRecodingMath CollatzMultiplierCore CollatzMultiplierWitness CollatzMultiplierBound \
    SmallMachineUTrace SmallMachineUAlarm SmallMachineUEnvelopeLower SmallMachineUEnvelope \
    SmallMachineUEnvelopeRun SmallMachineUPeriodic SmallMachineUFromEnvelope \
    SmallMachineUEnvelopeNFA SmallMachineUCounter SmallMachineUProgress \
    SmallMachineRankCore SmallMachineRankScan SmallMachineRankValues SmallMachineRankLower \
    SmallMachineWidthAudit SmallMachineWeightAudit SmallMachineMethodAudit \
    SmallMachine14247Census \
    SmallMachineCostWindow SmallMachine17169Cert SmallMachine17169Arithmetic SmallMachine17169 \
    SmallMachine17169DFA SmallMachine17169Tight SmallMachine17169First SmallMachine17169Last \
    SmallMachine17169Cascade SmallMachine17169Chain SmallMachine17169Replay SmallMachine17169Table \
    SmallMachine17169Cycles SmallMachine17169Time SmallMachine17169Eval SmallMachine17169Classification \
    SmallMachineOrbitAudit SmallMachineExpansionAudit \
    SmallMachineRankStep SmallMachineRankCompare SmallMachineRankCheck \
    CollatzMultiplierMachine CollatzMultiplierRun CollatzMultiplierScale CollatzMultiplierClock \
    CollatzMultiplierExists CollatzMultiplierTrie CollatzMultiplierClassification \
    CollatzRecodingWitness CollatzRecodingLift CollatzRecodingCost CollatzRecodingExists \
    CollatzCompanionExclusions CollatzParityExclusion \
    CollatzMersenneGapTwo CollatzMersenneObstacle CollatzMersenneRigidity \
    CollatzMersenneClockGap CollatzMersenneOddBudget CollatzVisitBudget CollatzSecondBlock \
    CollatzBalancedRecord CollatzCutObstruction CollatzUniversalReturn CollatzPowerPrefixes \
    SmallMachineRankShadow SmallMachineRankLift SmallMachineRankNear SmallMachineRankDelay \
    SmallMachineRankOnes SmallMachineRankRise SmallMachineRankBarrier SmallMachineRankTrailing \
    SmallMachineRankHigh SmallMachineRankSeparation \
    SmallMachineRankCut SmallMachineRankCutWords SmallMachineRankCutScan \
    SmallMachineRankCutEdge SmallMachineRankCutCollision SmallMachineRankBand SmallMachineRankWait \
    SmallMachineRankZeros SmallMachineRankMinusLift SmallMachineRankMinusRise \
    SmallMachineRankMinusBarrier SmallMachineRankMinusHigh SmallMachineRankMinus \
    SmallMachineRankMarker SmallMachineRankFlank SmallMachineRankExposure SmallMachineRankShift \
    SmallMachineRankHighFlank SmallMachineRankHighWait \
    CollatzReachableCut \
    CollatzMersenneAfterShadowRigidity CollatzMersenneMerges CollatzMersenneHard \
    CollatzMersenneHardLift CollatzMersenneHardRealization CollatzMersenneAncestors \
    CollatzTiltedCarry CollatzTiltedWidth CollatzTiltedRecord CollatzTiltedFamily \
    CollatzTiltedDensity CollatzTiltedChecks CollatzTiltedSparse CollatzTiltedDelay \
    CollatzAdaptiveProbe CollatzAdaptiveSeparation CollatzAdaptiveBranch CollatzAdaptiveMemory \
    CollatzParityWords CollatzRewriteBarrier CollatzMersenneShadow \
    CollatzMersenneShadowExitEntry CollatzMersenneShadowExit \
    CollatzMersenneRationalShadow CollatzMersenneSecondary CollatzMersenneShells \
    CollatzShadowTailTest CollatzWidthGrowth CollatzZeroTail CollatzTailControl \
    CollatzRosser CollatzUnitGuard CollatzDyadicGuard CollatzRegisterTable \
    CollatzSparseMachine CollatzIndependence CollatzTwoUnit CollatzReturnDensity \
    CollatzShortConjugacy CollatzPairedCollision CollatzTernaryHistory \
    CollatzHankelBox CollatzHankelGrowth CollatzRankExample \
    CollatzOrderJump CollatzRepeatOrder CollatzOrderDichotomy \
    CollatzSpanBound CollatzQuadratic CollatzLinearContinuation \
    CollatzBitRealize CollatzIntegerRigidity CollatzOrderBounds CollatzOrderExamples \
    CollatzSparseEvens CollatzBalancedPairs \
    CollatzPairDigits CollatzPairWindows CollatzPairCarry CollatzPairPascal \
    CollatzPairScale CollatzPairBitPlanes CollatzPairColumnBalance \
    CollatzPairGap CollatzPairCertificate CollatzPairOrder CollatzPairTests \
    CollatzPairNo11 CollatzPairNo11Rank CollatzPairNo11Order CollatzPairNo11Certificate \
    CollatzPairLocalRecoding CollatzPairIsolatedPulse CollatzPairRecodingBridge \
    CollatzPairLocalDescent CollatzPairRecodingPast CollatzPairFactorSeparation \
    CollatzInterleavedRepeats CollatzMarkerSchedule CollatzMarkerProjection \
    CollatzCycleWords CollatzBlockHandoffOffset CollatzCycleSpacing CollatzCycleSplit CollatzCycleComparators \
    CollatzCycleSyndromes CollatzCycleModuli CollatzCycleHull \
    CollatzAlternatingCertificate CollatzPeriodicCenters CollatzPeriodicDigitRules \
    CollatzAlternatingDescent CollatzAlternatingValuation CollatzAlternatingRank \
    CollatzNearestInteger CollatzNearestSigns \
    CollatzGapLanguage CollatzGapCorrection CollatzSeedBound CollatzGapWeight \
    CollatzGapOccupancy CollatzBalancedGaps CollatzMinimumSeed \
    CollatzParityBudget CollatzNaturalApprox CollatzThreeExit CollatzBoundedError
  do
    lean -o "$build_dir/$module.olean" "$module.lean"
  done
)
```

The nine scanner conservation modules use Mathlib. Follow the [cache and replay instructions](../notes/scanner-conservation.md#verification) to run the [conservation check](../tools/check_conservation.py) outside the default Lean build.

The two nearest-integer proofs over the real numbers also use Mathlib. From a Mathlib `v4.29.0` checkout, fetch the needed compiled libraries with `lake exe cache get Mathlib.Data.Real.Archimedean Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity`. Set `NUMLOGIC` to the absolute path of this repository and run the following from the checkout. This builds the integer tests and real theorems together and reports the axioms used by the headline statements.

```sh
export NUMLOGIC=/absolute/path/to/numlogic
lake env bash -es <<'SH'
  build_dir=$(mktemp -d)
  trap 'rm -rf -- "$build_dir"' EXIT
  export LEAN_PATH="$build_dir:$LEAN_PATH"
  cd "$NUMLOGIC"
  for src in CollatzDescent CollatzDyadicGuard CollatzTwoUnit CollatzTernaryHistory \
    CollatzBalancedPairs CollatzNearestInteger CollatzNearestSigns \
    mathlib/CollatzNearestShadow mathlib/CollatzNearestEquivalence
  do
    lean -o "$build_dir/${src##*/}.olean" "$src.lean"
  done
  lean --stdin <<EOF
import CollatzNearestEquivalence
import CollatzNearestSigns
#print axioms CollatzNearestEquivalence.aligned_iff_nearest
#print axioms CollatzNearestEquivalence.decode_tube
#print axioms CollatzNearestEquivalence.no11_iff_nearest
#print axioms CollatzNearestShadow.isolated_ones_arcs
#print axioms CollatzNearestSigns.integer_shadow_iff
EOF
SH
```
