import CollatzPositiveDensity
import CollatzPredecessorDensity
import CollatzReentryDensity

/-!
# Matching Mazur's two releases to the hypotheses in numlogic

This audit uses the releases' Lean toolchain and the repository's existing
CollatzReentryDensity source. The usual Std-only build does not import the
external Mathlib projects.
-/

namespace MazurStatementBridge

open CollatzReentryDensity

private theorem iterate_eq (t n : ℕ) :
    CollatzPositiveDensity.step^[t] n = ordinaryIterate n t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, ordinaryIterate]
    simp only [CollatzPositiveDensity.step, ordinaryStep, even_iff_two_dvd,
      Nat.dvd_iff_mod_eq_zero]

private theorem deadline_eq (C : ℝ) :
    CollatzPositiveDensity.fastConvergent C =
      fun n : ℕ => 0 < n ∧ ∃ k : ℕ, (k : ℝ) ≤ C * Real.log n ∧ ordinaryIterate n k = 1 := by
  funext n
  simp only [CollatzPositiveDensity.fastConvergent, iterate_eq]

/-- The two counting functions count distinct starts strictly below X. -/
private theorem count_eq (P : ℕ → Prop) (X : ℕ) :
    @Nat.count P (fun n => Classical.propDecidable (P n)) X = count P X := by
  classical
  simp only [Nat.count, List.countP_eq_length_filter, count, below]

/-- The positive rational and cutoff come from Mazur. The clock, distinct-start
count, and inclusive deadline use the conventions in our fast-entry argument. -/
theorem positive_density_ordinary_deadline :
    ∃ c : ℚ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (c : ℝ) * X ≤ (count (fun n => 0 < n ∧ ∃ k : ℕ,
        (k : ℝ) ≤ (523 / 50 : ℝ) * Real.log n ∧ ordinaryIterate n k = 1) X : ℝ) := by
  refine ⟨CollatzPositiveDensity.densityConstant, CollatzPositiveDensity.densityConstant_pos,
    CollatzPositiveDensity.cutoff, ?_⟩
  intro X hX
  have h := CollatzPositiveDensity.positive_density X hX
  simpa only [CollatzPositiveDensity.countBelow, count_eq, deadline_eq] using h

/-- The released real density estimate implies the exact local integer
predicate for every positive target prime to three. -/
theorem fixed_targets : FixedTargetPredecessorDensity := by
  classical
  intro y hy hy3
  obtain ⟨c, hc, X₀, lower⟩ :=
    CollatzPredecessorDensity.predecessors_positive_lower_density hy
      (fun h => hy3 (Nat.mod_eq_zero_of_dvd h))
  obtain ⟨D, hD⟩ := exists_nat_ge (1 / c)
  have hDc : 1 ≤ (D : ℝ) * c := (div_le_iff₀ hc).mp hD
  have positiveD : 0 < D := by
    exact_mod_cast lt_of_lt_of_le (one_div_pos.mpr hc) hD
  refine ⟨D, positiveD, X₀, ?_⟩
  intro X hX
  have mass := lower X hX
  change c * (X : ℝ) ≤ (@Nat.count _ (fun _ => Classical.propDecidable _) X : ℝ) at mass
  rw [count_eq] at mass
  change c * (X : ℝ) ≤
    (count (fun n => 0 < n ∧ ∃ t, CollatzPositiveDensity.step^[t] n = y) X : ℝ) at mass
  simp only [iterate_eq] at mass
  have bound : (X : ℝ) ≤ (D : ℝ) *
      (count (fun n => 0 < n ∧ ∃ t, ordinaryIterate n t = y) X : ℝ) := calc
    (X : ℝ) = 1 * X := (one_mul _).symm
    _ ≤ ((D : ℝ) * c) * X := mul_le_mul_of_nonneg_right hDc (Nat.cast_nonneg X)
    _ = D * (c * X) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg D)
  exact_mod_cast bound

/-- The density-one subsequence criterion with the external input supplied. -/
theorem exact_nine_criterion :
    DensityOneSubsequence ↔ ∀ n : ℕ, 0 < n → CollatzCoalescence.ReachesCycle n :=
  criterion_from_fixed_targets fixed_targets

end MazurStatementBridge
