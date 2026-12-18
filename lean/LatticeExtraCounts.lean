import LatticeExtraCatalog
import LatticeClassification

/-!
# Four additional signed counts for ABN Open Problem 2

The fixed-point count is independent of either native evaluation. The
periods 3 and 11 require only the existing nonnegative catalog evaluation.
Period 19 also uses a native decision for its negative search.
-/

namespace Lattice2465

theorem extraNineteen : extraSweep 19 = true := by native_decide

theorem counts_three (n : Nat) :
    Counts n 3 (n + 3*binom n 2 + binom n 3) :=
  counts_three_of_sweep classExhaustive n

theorem counts_eleven (n : Nat) :
    Counts n 11 (n + binom n 2) :=
  counts_eleven_of_sweep classExhaustive n

theorem counts_nineteen (n : Nat) :
    Counts n 19 (15*binom n 2 + 13*binom n 3 + 4*binom n 4 + binom n 5) :=
  counts_nineteen_of_checks classExhaustive extraNineteen n

/-- Count cycles up to coordinate permutations and cyclic time shifts.
The number of dimensions is arbitrary, including zero. -/
theorem additional_signed_counts (n : Nat) :
    Counts n 1 (n + 1) ∧
    Counts n 3 (n + 3*binom n 2 + binom n 3) ∧
    Counts n 11 (n + binom n 2) ∧
    Counts n 19 (15*binom n 2 + 13*binom n 3 + 4*binom n 4 + binom n 5) :=
  ⟨counts_one n, counts_three n, counts_eleven n, counts_nineteen n⟩

end Lattice2465
