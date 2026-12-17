import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorbing polynomial factors into a rate estimate

The lower estimate keeps the original band of possible widths. The
upper estimate holds at every sufficiently large width. Adding one
inside the logarithm permits the counting function to vanish.
-/
namespace SmallMachineRank.Entropy

/-- A fixed logarithmic cost is eventually bounded by any positive
linear allowance. Apply log x ≤ x − 1 after a constant rescaling. -/
theorem log_allowance (d : ℕ) (ε : ℝ) (pos : 0 < ε) :
    ∃ U : ℕ, ∀ n ≥ U, (d:ℝ)*Real.log ((n:ℝ)+2) ≤ (n:ℝ)*ε := by
  have half : 0 < ε/2 := by positivity
  let K := ((d:ℝ)+1)/(ε/2)
  have hk : 0 < K := by unfold K; positivity
  have slope : (d:ℝ)/K ≤ ε/2 := by
    rw [div_le_iff₀ hk]
    unfold K
    rw [mul_div_cancel₀ _ half.ne']
    linarith
  let C := (d:ℝ)*(Real.log K + 2/K)
  obtain ⟨U,large⟩ := exists_nat_gt (C/(ε/2))
  refine ⟨U,?_⟩
  intro n hn
  have cap : C ≤ (n:ℝ)*(ε/2) := by
    rw [← div_le_iff₀ half]
    exact large.le.trans (Nat.cast_le.mpr hn)
  have bound : Real.log ((n:ℝ)+2) ≤ (n:ℝ)/K + (Real.log K + 2/K) := by
    have p : 0 < (n:ℝ)+2 := by positivity
    have l := Real.log_le_sub_one_of_pos (div_pos p hk)
    rw [Real.log_div p.ne' hk.ne',add_div] at l
    linarith
  calc
    _ ≤ (d:ℝ)*((n:ℝ)/K + (Real.log K + 2/K)) :=
      mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)
    _ = (n:ℝ)*((d:ℝ)/K) + C := by unfold C; ring
    _ ≤ (n:ℝ)*(ε/2) + (n:ℝ)*(ε/2) :=
      add_le_add (mul_le_mul_of_nonneg_left slope (Nat.cast_nonneg _)) cap
    _ = _ := by ring

theorem lower_rate (f : ℕ → ℕ) (H : ℝ) (C d T₀ : ℕ)
    (h : ∀ T ≥ T₀, ∃ n, T ≤ n ∧ n ≤ T+C ∧
      (n:ℝ)*H ≤ Real.log (1+(f n:ℝ)) + (d:ℝ)*Real.log ((n:ℝ)+2))
    (ε : ℝ) (pos : 0 < ε) :
    ∃ U : ℕ, ∀ T ≥ U, ∃ n, T ≤ n ∧ n ≤ T+C ∧
      (n:ℝ)*(H-ε) ≤ Real.log (1+(f n:ℝ)) := by
  obtain ⟨N,cost⟩ := log_allowance d ε pos
  refine ⟨max T₀ N,?_⟩
  intro T ht
  obtain ⟨n,left,right,bound⟩ := h T (le_trans (le_max_left _ _) ht)
  refine ⟨n,left,right,?_⟩
  have small := cost n (le_trans (le_max_right _ _) (ht.trans left))
  rw [mul_sub]
  linarith

theorem upper_rate (f : ℕ → ℕ) (H : ℝ) (d : ℕ)
    (h : ∀ n : ℕ, Real.log (1+(f n:ℝ)) ≤ (n:ℝ)*H + (d:ℝ)*Real.log ((n:ℝ)+2))
    (ε : ℝ) (pos : 0 < ε) :
    ∃ U : ℕ, ∀ n ≥ U, Real.log (1+(f n:ℝ)) ≤ (n:ℝ)*(H+ε) := by
  obtain ⟨N,cost⟩ := log_allowance d ε pos
  refine ⟨N,?_⟩
  intro n hn
  rw [mul_add]
  exact (h n).trans (add_le_add_right (cost n hn) _)

end SmallMachineRank.Entropy
