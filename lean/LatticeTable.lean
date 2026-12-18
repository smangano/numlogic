import LatticeExtraCounts
import LatticeReplay84
import LatticeReplay103

/-!
# All ten lengths in Albertin, Bradshaw and Nguyen, Table 1

Signed integer tuples in arbitrary finite dimension. Counts identifies
coordinate permutations and choices of starting phase. The claim makes
no restriction on which other least periods may occur.
-/

namespace Lattice2465

/-- Open Problem 2, with the equivalence convention of Table 1. -/
theorem table_counts (n : Nat) :
    Counts n 1 (n + 1) ∧
    Counts n 2 n ∧
    Counts n 3 (n + 3*binom n 2 + binom n 3) ∧
    Counts n 5 (binom n 2) ∧
    Counts n 8 (5*binom n 2 + 11*binom n 3 + 6*binom n 4 + binom n 5) ∧
    Counts n 11 (n + binom n 2) ∧
    Counts n 19 (15*binom n 2 + 13*binom n 3 + 4*binom n 4 + binom n 5) ∧
    Counts n 46 (binom n 2) ∧
    Counts n 84 (5*binom n 2) ∧
    Counts n 103 (binom n 2) := by
  obtain ⟨two, five, eight, fortySix⟩ := signed_counts n
  obtain ⟨one, three, eleven, nineteen⟩ := additional_signed_counts n
  exact ⟨one, two, three, five, eight, eleven, nineteen, fortySix,
    Replay.counts84 n, Replay.counts103 n⟩

-- Use the same names in the audit as in the two replay modules.
open Replay in
#print axioms table_counts

end Lattice2465
