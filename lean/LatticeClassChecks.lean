import LatticeExtraCounts
import LatticeLongActiveEval

namespace Lattice2465.Tests

-- The planar baseline and two higher-dimensional examples.
example : Counts 2 8 5 := (signed_counts 2).2.2.1
example : Counts 3 8 26 := (signed_counts 3).2.2.1
example : Counts 5 8 191 := (signed_counts 5).2.2.1
example : Counts 10 46 45 := (signed_counts 10).2.2.2

-- Check the empty dimension, the planar table and higher-dimensional lifts.
example : Counts 0 1 1 := counts_one 0
example : Counts 0 19 0 := counts_nineteen 0
example : Counts 2 1 3 := counts_one 2
example : Counts 2 3 5 := counts_three 2
example : Counts 2 11 3 := counts_eleven 2
example : Counts 2 19 15 := counts_nineteen 2
example : Counts 3 3 13 := counts_three 3
example : Counts 3 19 58 := counts_nineteen 3
example : Counts 5 19 301 := counts_nineteen 5

-- Incomplete and redundant lists must fail their respective tests.
example : NegativeSearch.search 3 [[-10]] 3 (NegativeSearch.initial 5) = false :=
  by decide +kernel
example : ValidReps 3 [[-10], [-5]] = false := by decide +kernel

-- Bounds on magnitudes and exact counts of active steps, not orbit counts.
example {n : Nat} {z : Fin n → Int} (h : orbit z 84 = z) (neg : ∃ i, z i < 0) :
    ∃ s, ∀ i, -8460 ≤ orbit z s i ∧ orbit z s i ≤ 0 :=
  smallNegativeOfBound z 52 8461 (by decide) (by decide) (by decide) h neg
example {n : Nat} {z : Fin n → Int} (h : orbit z 103 = z) (neg : ∃ i, z i < 0) :
    ∃ s, ∀ i, -1385 ≤ orbit z s i ∧ orbit z s i ≤ 0 :=
  smallNegativeOfBound z 64 1386 (by decide) (by decide) (by decide) h neg

#check @period_classification
#check @period_gap
#check signed_counts
#print axioms listedNonneg
#print axioms classification_of_sweep
#print axioms formulas_of_sweep
#print axioms classExhaustive
#print axioms period_classification
#print axioms period_gap
#print axioms signed_counts
#check additional_signed_counts
#print axioms smallNegativeOfBound
#print axioms NegativeSearch.complete
#print axioms extra_of_checks
#print axioms counts_one
#print axioms counts_three_of_sweep
#print axioms counts_eleven_of_sweep
#print axioms counts_nineteen_of_checks
#print axioms extraNineteen
#print axioms counts_three
#print axioms counts_eleven
#print axioms counts_nineteen
#print axioms additional_signed_counts
#check @active84
#check @active103
#print axioms active84_of_checks
#print axioms active103_of_checks
#print axioms longActiveVerified
#print axioms active84
#print axioms active103

end Lattice2465.Tests
