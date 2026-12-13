import CollatzDensityWindows

/-!
# Comparing the density in a fixed residue class to the whole interval

An aligned block containing both labels requires at least one change between
adjacent integers. This finite counting fact applies to any labels, including
the (classical, possibly undecidable) predicate that an orbit reaches 1.
-/

namespace CollatzDensityDiscrepancy

open CollatzDensityWindows

private theorem one_le_tally_of_true (label : Nat → Bool) (s a k : Nat) (ha : a < k)
    (hit : label (s+a) = true) : 1 ≤ tally label s k := by
  have cut : k = (a+1)+(k-(a+1)) := by omega
  rw [cut, tally_add, tally, hit]
  simp only [if_true]
  omega

private theorem tally_clean (label : Nat → Bool) (s w a : Nat) (ha : a < w)
    (clean : tally (boundary label) s w = 0) :
    tally label s w = w*(label (s+a)).toNat := by
  have flat := constant_before label s w clean
  rw [flat a (by omega)]
  cases v : label s with
  | true =>
    simpa using (tally_full_iff label s w).mpr (fun i hi => (flat i (by omega)).trans v)
  | false =>
    by_cases empty : tally label s w = 0
    · simp [empty]
    · obtain ⟨i, small, hit⟩ := has_label label s w (by omega)
      rw [flat i (by omega), v] at hit
      contradiction

/-- For one slab, disagreement with the selected cell costs at most
width minus one times the number of adjacent changes. -/
private theorem slab (label : Nat → Bool) (s w a : Nat) (ha : a < w) :
    tally label s w ≤ w*(label (s+a)).toNat + (w-1)*tally (boundary label) s w ∧
    w*(label (s+a)).toNat ≤ tally label s w + (w-1)*tally (boundary label) s w := by
  by_cases z : tally (boundary label) s w = 0
  · simp [z, tally_clean label s w a ha z]
  · have budget := Nat.mul_le_mul_left (w-1)
      (show 1 ≤ tally (boundary label) s w by omega)
    simp only [Nat.mul_one] at budget
    cases v : label (s+a) with
    | false =>
      have short : tally label s w < w := by
        have leq := tally_le label s w
        have ne : tally label s w ≠ w := by
          intro full
          have := (tally_full_iff label s w).mp full a ha
          simp_all
        omega
      simp only [Bool.toNat_false, Nat.mul_zero, Nat.zero_add, Nat.zero_le, and_true]
      omega
    | true =>
      have := one_le_tally_of_true label s a w ha v
      have := tally_le label s w
      simp only [Bool.toNat_true, Nat.mul_one]
      omega

/-- Compare all labels below w*N with the same-offset representatives of
the N successive blocks. The rightmost change (at w*N-1) is allowed in
the error so that adjacent slabs can be concatenated directly. -/
theorem aligned_discrepancy (label : Nat → Bool) (w a N : Nat) (ha : a < w) :
    let whole := tally label 0 (w*N)
    let scaled := w*tally (fun j => label (w*j+a)) 0 N
    let bound := (w-1)*tally (boundary label) 0 (w*N)
    whole ≤ scaled+bound ∧ scaled ≤ whole+bound := by
  dsimp only
  induction N with
  | zero => simp [tally]
  | succ N ih =>
    have h := slab label (w*N) w a ha
    simp only [Nat.mul_succ, tally_add, Nat.zero_add, tally,
      Nat.mul_add]
    cases v : label (w*N+a) <;> simp [v] at h ⊢ <;> omega

/-- The points of residue a below X consist of the representatives of the
complete slabs, and possibly one in the last slab. -/
def rowCount (label : Nat → Bool) (w a X : Nat) : Nat :=
  tally (fun j => label (w*j+a)) 0 (X/w) +
    if a < X%w then (label (w*(X/w)+a)).toNat else 0

/-- At any cutoff (including one in the interior of a slab) the
incomplete slab costs at most w in addition to the boundary error. -/
theorem arbitrary_discrepancy (label : Nat → Bool) (w a X : Nat) (ha : a < w) :
    let whole := tally label 0 X
    let scaled := w*rowCount label w a X
    let bound := (w-1)*tally (boundary label) 0 X + w
    whole ≤ scaled+bound ∧ scaled ≤ whole+bound := by
  dsimp only
  let N := X/w
  let r := X%w
  have repr : w*N+r=X := Nat.div_add_mod X w
  have small : r < w := Nat.mod_lt _ (by omega)
  have split (f : Nat → Bool) :
      tally f 0 X = tally f 0 (w*N) + tally f (w*N) r := by
    conv => lhs; rw [← repr]
    simp only [tally_add, Nat.zero_add]
  have h := aligned_discrepancy label w a N ha
  have tail := tally_le label (w*N) r
  have edges : (w-1)*tally (boundary label) 0 (w*N) ≤ (w-1)*tally (boundary label) 0 X := by
    apply Nat.mul_le_mul_left
    rw [split]
    omega
  have lastLabel : (if a < r then (label (w*N+a)).toNat else 0) ≤ 1 := by
    split <;> cases label (w*N+a) <;> decide
  have last := Nat.mul_le_mul_left w lastLabel
  simp only [Nat.mul_one] at last
  change _ ≤ w*(tally _ 0 N + (if a < r then (label (w*N+a)).toNat else 0))+_ ∧
    w*(tally _ 0 N + (if a < r then (label (w*N+a)).toNat else 0)) ≤ _
  simp only [Nat.mul_add]
  rw [split label]
  omega

/-- Little-o comparison along *all* cutoffs in integer arithmetic.
For every precision K both sides of the discrepancy are bounded by X/K
eventually when adjacent label changes have density zero. -/
theorem discrepancy_is_negligible (label : Nat → Bool) (w a : Nat) (ha : a < w)
    (rare : ∀ k : Nat, ∃ cutoff, ∀ X ≥ cutoff, k * tally (boundary label) 0 X ≤ X) :
    ∀ k : Nat, ∃ cutoff, ∀ X ≥ cutoff,
      let whole := tally label 0 X
      let scaled := w*rowCount label w a X
      k*whole ≤ k*scaled + X ∧ k*scaled ≤ k*whole + X := by
  intro k
  obtain ⟨B, bound⟩ := rare (2*k*(w-1))
  refine ⟨max B (2*k*w), ?_⟩
  intro X large
  have err := bound X (Nat.le_trans (Nat.le_max_left _ _) large)
  have endpoint := Nat.le_trans (Nat.le_max_right _ _) large
  have budget : k*((w-1)*tally (boundary label) 0 X+w) ≤ X := by
    simp only [Nat.mul_assoc] at err endpoint
    rw [Nat.mul_add]
    omega
  obtain ⟨left, right⟩ := arbitrary_discrepancy label w a X ha
  have l := Nat.mul_le_mul_left k left
  have r := Nat.mul_le_mul_left k right
  rw [Nat.mul_add] at l r
  dsimp only
  omega

end CollatzDensityDiscrepancy
