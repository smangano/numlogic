import SmallMachineRankChoose
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The probability of a single word at the threshold weight

Use natural logarithms for the entropy. Rounding the threshold upward
changes the log probability by at most the log odds, here at most log 4.
-/
namespace SmallMachineRank.Entropy

noncomputable def freq : ℝ := Real.log 2 / Real.log 3

noncomputable def entropy : ℝ :=
  -(freq * Real.log freq + (1-freq) * Real.log (1-freq))

private theorem log_three_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

theorem freq_pos : 0 < freq :=
  div_pos (Real.log_pos (by norm_num)) log_three_pos

theorem freq_lt : freq < 1 := by
  rw [freq,div_lt_iff₀ log_three_pos,one_mul]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem freq_gt : 1-freq < freq := by
  have half : (1:ℝ)/2 < freq := by
    rw [freq,lt_div_iff₀ log_three_pos]
    have h := Real.log_lt_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) < 2^2)
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  linarith

theorem threshold_le_iff (n k : ℕ) : (n:ℝ)*freq ≤ k ↔ threshold n ≤ k := by
  rw [freq,← mul_div_assoc,div_le_iff₀ log_three_pos,
    ← Real.log_pow,← Real.log_pow,Real.log_le_log_iff (by positivity) (by positivity),
    ← threshold_iff]
  norm_cast

theorem threshold_log (n : ℕ) :
    (n:ℝ)*freq ≤ threshold n ∧ (threshold n:ℝ) ≤ n*freq + 1 := by
  refine ⟨(threshold_le_iff n _).mpr (le_refl _),?_⟩
  cases h : threshold n with
  | zero =>
    have := freq_pos
    simp only [Nat.cast_zero]
    positivity
  | succ k =>
    have lt : (k:ℝ) < n*freq :=
      lt_of_not_ge fun ge => by have := (threshold_le_iff n k).mp ge; omega
    rw [Nat.cast_succ]
    exact add_le_add_left lt.le _

private theorem log_odds :
    0 ≤ Real.log freq - Real.log (1-freq) ∧
    Real.log freq - Real.log (1-freq) ≤ 2 * Real.log 2 := by
  have fp := freq_pos
  have qp : 0 < 1-freq := sub_pos.mpr freq_lt
  refine ⟨sub_nonneg.mpr (Real.log_le_log qp freq_gt.le),?_⟩
  have lo : (4:ℝ)*freq ≤ 3 := by
    have h := (threshold_le_iff 4 3).mpr (threshold_min (by decide))
    norm_num at h
    exact h
  have ratio : freq / (1-freq) ≤ 2^2 :=
    (div_le_iff₀ qp).mpr (by linarith)
  rw [← Real.log_div fp.ne' qp.ne']
  have h := Real.log_le_log (div_pos fp qp) ratio
  rw [Real.log_pow] at h
  norm_num at h
  exact h

theorem log_weight (n : ℕ) :
    -(n:ℝ)*entropy ≤ Real.log (freq^(threshold n)*(1-freq)^(n-threshold n)) ∧
    Real.log (freq^(threshold n)*(1-freq)^(n-threshold n)) ≤
      -(n:ℝ)*entropy + 2 * Real.log 2 := by
  have fp := freq_pos
  have qp : 0 < 1-freq := sub_pos.mpr freq_lt
  have exact_weight :
      Real.log (freq^(threshold n)*(1-freq)^(n-threshold n)) =
        -(n:ℝ)*entropy + ((threshold n:ℝ)-n*freq) *
          (Real.log freq - Real.log (1-freq)) := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Nat.cast_sub (threshold_le n),entropy]
    ring
  rw [exact_weight]
  obtain ⟨lo,hi⟩ := threshold_log n
  obtain ⟨pos,cap⟩ := log_odds
  exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr lo) pos),
    add_le_add_right ((mul_le_of_le_one_left pos (by linarith)).trans cap) _⟩

end SmallMachineRank.Entropy
