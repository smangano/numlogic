import LatticeCounts
import LatticeCatalogEval

/-!
# Short cycles of the integer lattice Collatz map in every dimension

The only native decision used below is the finite catalog sweep. The signed
box check and the checks on the individual catalog supports use kernel
reduction. Counts identify coordinates up to permutation and ignore the
choice of starting phase.
-/
namespace Lattice2465

variable {n : Nat} {z : Fin n → Int} {p : Nat}

/-- Every nonzero cycle with at least 24/65 all-even inputs, or every
nonzero nonnegative cycle of least period below 149, is on the list.
The second number in each case counts all-even inputs in a least period. -/
theorem period_classification (h : Least z p) (nz : ∃ i, z i ≠ 0)
    (region : 24*p ≤ 65*evenCount z p ∨ ((∀ i, 0 ≤ z i) ∧ p < 149)) :
    (p = 2 ∧ evenCount z p = 1) ∨ (p = 5 ∧ evenCount z p = 2) ∨
    (p = 8 ∧ evenCount z p = 3) ∨ (p = 46 ∧ evenCount z p = 17) := by
  obtain ⟨listed, count⟩ := classification_of_sweep classExhaustive h nz region
  rcases listed with rfl | rfl | rfl | rfl <;> simp_all [tableEven]

/-- No nonnegative cycle in any finite dimension has least period 47–148. -/
theorem period_gap (nn : ∀ i, 0 ≤ z i) (lo : 46 < p) (hi : p < 149) :
    ¬ Least z p := by
  intro h
  have listed := (short_classification classExhaustive h nn
    (h.nonzero (by omega)) hi).1
  unfold Listed at listed
  omega

/-- Partial answer to Albertin, Bradshaw and Nguyen, Open Problem 2.
All four counts apply to signed tuples of arbitrary finite dimension. -/
theorem signed_counts (n : Nat) :
    Counts n 2 n ∧ Counts n 5 (binom n 2) ∧
    Counts n 8 (5 * binom n 2 + 11 * binom n 3 + 6 * binom n 4 + binom n 5) ∧
    Counts n 46 (binom n 2) :=
  formulas_of_sweep classExhaustive n

end Lattice2465
