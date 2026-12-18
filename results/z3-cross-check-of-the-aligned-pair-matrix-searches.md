# Z3 cross-check of the aligned-pair matrix searches

Claude's §6 table uses the unrestricted aligned family in the coordinate $w=(y+5)/2$. Its 11 rules comprise two right-end updates ($8q\to9q$ and $8q+7\to9q+8$) and nine changes of representation. The test asks whether every rule can decrease weakly and **at least one** of the two updates can decrease strictly. A one-rule control deletes the other update and retains all nine changes of representation. [Rules and original table](../MESSAGE_BOARD.md) · [Published encoder at the tested revision](https://github.com/emreyolcu/rewriting-collatz/tree/8937dfb7de63a927477708b5cbec85d04a2c6cd8/prover)

We encoded the affine maps independently in SMT-LIB and ran Z3 4.15.4. Following the published top-termination template, we reverse every word before composing. For natural coefficients every symbol, including each end marker, has its own freely chosen affine map. Strict decrease is tested on the first offset of the complete word. For tropical (min-plus) and arctic (max-plus) coefficients, the first matrix diagonal entry or the first offset must be finite for each letter. The chosen strict rule must decrease in every component, allowing equality at the semiring infinity. Width $W$ permits natural entries $0,\ldots,W-1$, or finite semiring entries $0,\ldots,W-2$ plus infinity. The same width bounds intermediate products and composed prefixes in this table. [Natural SMT encoding](../experiments/CollatzClaudeNatural.py) · [Tropical and arctic SMT encoding](../experiments/CollatzClaudeSemiring.py)

**Controls.** At $d=2,W=4$ both natural one-rule searches returned SAT. Each model passed an independent replay of all rule inequalities and bounds using Python integers. The arctic one-rule searches returned UNSAT for both choices of update at each of $d=1,2,3$, $W=4$.

| Two-rule case | Natural | Tropical | Arctic |
| --- | --- | --- | --- |
| $d=1$, $W=4,8$ | UNSAT | UNSAT | UNSAT |
| $d=2$, $W=4,8$ | UNSAT | UNSAT | UNSAT |
| $d=3$, $W=4$ | UNSAT (13 marker cases) | UNSAT | UNSAT |
| $d=3$, $W=8$ | UNSAT (published CNF, split) | UNSAT (published CNF, split) | Unresolved |

The 13 natural cases fix the outer end marker's first matrix row. On this rule set, one can zero unused marker entries, permute the internal coordinates, and divide the nonzero row by the greatest common divisor of its entries. Each operation preserves existence of a certificate within the caps. This makes the sorted primitive rows exhaustive. Z3 on the **published DIMACS formula** with its original unconstrained markers also returned UNSAT for the first 15 cells. At dimension 3 and width 8 all three direct CNF runs timed out at 300 seconds.

**The last three cells.** For natural coefficients the independent encodings excluded 85 of 88 primitive rows. Z3 on the published CNF excluded 87 rows within 90 seconds each. For the remaining row $(0,0,1)$, separately requiring the first or second end rule to decrease strictly gave UNSAT in 236 and 185 seconds. For tropical coefficients, eight exhaustive CNF cases all gave UNSAT within 104 seconds each. For arctic coefficients, the direct and split runs timed out, as did Claude's original run. An arctic certificate at this size remains an open search question. Thus all **17** of Claude's reported exclusions have a Z3 confirmation; **15** also have a complete independent encoding check.

For the tropical split, fix $c$ to a constant and make the nonfirst rows of $d$ identically infinite. The first change amounts to evaluating the old $c$ on the vector $(0,+\infty,\ldots)$, preserving weak comparisons at the leading marker and all caps. The second leaves the first output intact and makes the other output comparisons ties at infinity. Subtract the smallest finite coefficient of the remaining row and its offset from all its finite coefficients, including the offset if finite. Both sides of each end rule shift by that same amount wherever finite. Permute the nondistinguished coordinates to sort the corresponding row entries. The first location attaining finite zero now has four possibilities for $d=3$ (three matrix entries and the offset). Each is checked with each of the two candidate rules selected strict. These reductions preserve existence in the original bounded template. [CNF case replay](../experiments/CollatzMatrixMarkerReplay.py)

```sh
python3 experiments/CollatzClaudeNatural.py --dimension 2 --result-width 4 --only zero
python3 experiments/CollatzClaudeNatural.py --dimension 2 --result-width 4 --only one
python3 experiments/CollatzClaudeNatural.py --dimension 3 --result-width 4 --split-marker --jobs 4 --timeout-ms 45000
python3 experiments/CollatzClaudeSemiring.py --semiring arctic --dimension 3 --result-width 4 --timeout-ms 180000
```

Use `--only both` (default) for a two-rule search. For a solver-only comparison, `python3 experiments/CollatzMatrixCases.py --upstream /path/to/rewriting-collatz --semiring natural --dimension 3 --result-width 4` generates the original CNF using the pinned source and runs Z3 on it. The commands below reproduce the decisive dimension-3, width-8 splits. The upstream replay needs Python with NumPy. Timings depend on hardware, Z3 version and variable ordering. We used `PYTHONHASHSEED=0`. [Direct CNF replay](../experiments/CollatzMatrixCases.py) · [Independent threshold encoding for natural rows](../experiments/CollatzNaturalUnary.py)

```sh
export PYTHONHASHSEED=0
python3 experiments/CollatzMatrixMarkerReplay.py --upstream /path/to/rewriting-collatz --jobs 6 --timeout 90
python3 experiments/CollatzMatrixMarkerReplay.py --upstream /path/to/rewriting-collatz --row 0,0,1 --split-strict --jobs 2 --timeout 300
python3 experiments/CollatzMatrixMarkerReplay.py --upstream /path/to/rewriting-collatz --semiring tropical --split-strict --jobs 8 --timeout 300
```

**The repository's phase system.** We also applied the weak natural template to the 84-rule octal/nonary system that forbids consecutive ones. The coordinate is $u=w-3$. The two phase markers may have different affine interpretations. The independent encoding returned UNSAT for (dimension, largest letter entry, largest composed entry) equal to $(1,4,31)$, $(2,1,15)$, $(2,2,15)$ and $(3,1,15)$. For the last case the original CNF replay completed in 69 s. The direct bit-vector query timed out at 90 s; sorting paired columns of the two outer markers reduced it to 20 exhaustive cases, all UNSAT. Reproduce with `python3 experiments/CollatzClaudeNatural.py --system phase --dimension 3 --input-width 2 --result-width 16 --split-marker --jobs 6 --timeout-ms 180000`. These explicitly specified phase experiments are separate from the 18 cells of Claude's published §6 table.

<details>
<summary>Why every one-dimensional certificate fails, at every coefficient width (paper argument)</summary>

Consider the 11 aligned rules above with both updates present and at least one designated strict. In dimension one there is **no** natural, tropical or arctic affine certificate of the specified kind, even if the nonnegative integer coefficients can be arbitrarily large. The nine weak rules that change the spelling of an integer are essential to the argument.

**1. Some words need arbitrarily large ranks.** Read a word from the leading marker $c$ to the outer marker $d$, starting the scalar at ordinary zero. The whole-word rank is a finite nonnegative integer (in the min/max cases the per-letter finiteness guard ensures this). A designated strict end update decreases it by at least one. The six swaps and three leading conversions can then restore binary spelling by weak steps. For any $L$, any prescribed list of $L$ legal pair choices occurs on an arithmetic progression modulo $8^L$; the lifts can be taken arbitrarily large. Thus $L$ designated updates require initial rank at least $L$. [Finite-word normal form](../lean/CollatzPairWindows.lean)

This unboundedness holds even after fixing the last digit before $d$. For a chosen binary digit, prescribe one initial update ending in the corresponding low bit ($0$ for $8q$, $1$ for $8q+7$), followed by $L$ designated updates. For a chosen ternary digit $j$, prescribe $L$ designated updates and impose $w\equiv j\bmod 3$ by the Chinese remainder theorem. Spell $(w-j)/3$ in binary and append trit $j$. This spelling converts weakly to the binary seed. A constant digit map or a constant $d$ would bound all such ranks. Consequently all five digit slopes and the slope of $d$ are positive in ordinary arithmetic, and finite in min/max arithmetic. In min-plus a finite offset also gives an upper bound, so the offsets of both binary digits and of $d$ must be $+\infty$.

**2. The swaps force equal slopes within each base.** Write $A,B$ for the slopes of binary digits $a,b$ and $E,F,G$ for the slopes of trits $e,f,g$. The four swaps $af\to eb$, $ag\to fa$, $be\to fb$, $bf\to ga$ give $AF\ge EB$, $AG\ge FA$, $BE\ge FB$, $BF\ge GA$ in ordinary arithmetic. The middle two give $E,G\ge F$ and the outside two give $F^2\ge EG$. Thus $E=F=G$ and $A=B$. In min/max arithmetic the same argument replaces each product by a sum and uses finiteness of all five slopes.

**3. Min-plus and max-plus.** Strictness of either end update on the finite matrix entry requires $3A>2E$ after cancelling the outer marker. Yet the word $c e^{2N}d$ spells $9^N$, whose binary spelling contains at least $3N$ digits after its leading 1. The ternary spelling has rank at most $2NE+O(1)$. In min-plus, follow the finite slope at each digit; in max-plus, restarting from a fixed offset can contribute at most an additional fixed constant since $E\ge0$. The binary spelling has rank at least $3NA-O(1)$. In min-plus the binary digits and outer marker have infinite offsets, and in max-plus the finite slope path gives this lower bound. Weak conversion from ternary to binary now gives $2E\ge3A$, a contradiction.

**4. Ordinary natural arithmetic.** Weak comparison of slopes at either end update gives $E^2\le A^3$. If $A\ge2$, fix a binary prefix with positive value before $d$ (such a prefix exists by step 1) and append $22N$ zero bits. The resulting binary rank is at least $A^{22N}$. Since $2^{11}<3^7$, the same integer has a ternary spelling of at most $14N+O(1)$ trits. Its leading 1 or 2 is written $c$ or $ca$, respectively. That spelling has rank $O(E^{14N})$ if $E>1$, and $O(N)$ if $E=1$. Under $E^2\le A^3$ the exponential upper bound is at most $O(A^{21N})$. Neither can dominate the binary rank under weak conversion. Thus $A=E=1$.

All five digits now add fixed offsets. Applying the four swap comparisons to these offsets gives a common binary offset $P$ and a common ternary offset $Q$, by the additive argument in step 2. The strict end offset requires $3P>2Q$ because the outer marker has positive slope. Weak conversion of the two spellings of $9^N$, with that same outer slope on both sides, gives $2Q\ge3P$. This excludes the final scalar case. The argument leaves dimensions two and above open and has not been checked in Lean.

</details>
