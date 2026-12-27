import SmallMachine1494SymbolicSpacing
import SmallMachine1494SymbolicDeep
import SmallMachine1494SymbolicCover

/-!
# Eleven states are necessary for a full regular lift certificate

The spacing theorem supplies a normalized record word as a factor
of an accepted word. The finite search refutes simultaneous liftability
at depth 12 and colorability by the nine live states available to a
ten-state reader. No length cutoff is assumed in the search proof.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

/-- Every depth-twelve liftable walk with this record schedule needs
at least ten colors on its cuts, even with free lift boundaries. -/
theorem record_not_nine {u : List Tag} (walk : Walk 13 4096 1 2 13 u)
    (valid : LiftDepth 12 (1 :: u)) : ¬ WordColorable (1 :: u) 12 9 :=
  Eleven.covered depth12_accepted u walk valid

/-- This applies to full certificates, including those accepting
spurious words. The record schedule uses closure on all accepted words. -/
theorem Recognizer.at_least_eleven {m : Nat} (A : Recognizer m) (c : Certificate A.accepts) :
    11 ≤ m := by
  by_cases small : m ≤ 10
  · obtain ⟨u, walk, _, valid, paint⟩ := A.spaced_word c small (by decide) 12 (by decide)
    exact (record_not_nine walk valid paint).elim
  · omega

end SmallMachine1494Symbolic
