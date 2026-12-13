import D5.S3.Analytic.PetojevicTamura.Dynamics.OriginalBridge
import D5.S3.Analytic.PetojevicTamura.Dynamics.ResidueCorrespondence
/-! Consequences of the pinned signed-state tail for standard shortcut Collatz. -/
namespace Numlogic.SynchronizationAudit

open UniformCoalescence PetojevicTamura.ResidueCorrespondence
open PetojevicTamura.OriginalBridge

/-- One constant gives a quantitative bound after logarithmic burn-in for every signed shift. -/
theorem allShiftsExplicit : ∃ C : ℝ, 0 < C ∧ ∀ (H : ℕ) (d : ℤ), d.natAbs ≤ H →
    ∀ (t : ℕ), 1 ≤ t →
    ((exceptionalResidues (burnLength H + t) d).card : ℝ) / (2 : ℝ) ^ (burnLength H + t) ≤
      C * (Real.sqrt (burnLength H : ℝ) + 34) / Real.sqrt t := by
  obtain ⟨C, hC, h⟩ := state_tail
  refine ⟨C, hC, fun H d hd t ht => ?_⟩
  rw [exceptional_fraction_eq_survival]
  exact survival_after_burn C hC.le h H d hd t ht

/-- This is the gap used for adjacent class members after the ten forced shortcuts. -/
theorem fixedShift19683 : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    ((exceptionalResidues n 19683).card : ℝ) / (2 : ℝ) ^ n ≤ C / Real.sqrt n := by
  obtain ⟨C, hC, h⟩ := state_tail
  let s : PairState := ⟨0, 19683⟩
  refine ⟨C * ((s.level : ℝ) + 1 + offsetMoment s), ?_, fun n hn => ?_⟩
  · have hmo : 0 ≤ offsetMoment s := Real.sqrt_nonneg _
    positivity
  · rw [exceptional_fraction_eq_survival]
    exact h s n hn

/-- Every positive shortcut horizon obeys the same bound, including horizons before burn-in. -/
theorem allHorizons : ∃ K : ℝ, 0 < K ∧ ∀ (d : ℤ) (n : ℕ), 1 ≤ n →
    ((exceptionalResidues n d).card : ℝ) / (2 : ℝ) ^ n ≤
    K * Real.sqrt ((burnLength d.natAbs : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1) := by
  obtain ⟨C, hC, h⟩ := allShiftsExplicit
  refine ⟨70 * (C + 1), by positivity, fun d n hn => ?_⟩
  let b := burnLength d.natAbs
  have hroot {u v : ℝ} (huv : u ≤ 4 * v) : Real.sqrt u ≤ 2 * Real.sqrt v := by
    calc
      _ ≤ Real.sqrt (4 * v) := Real.sqrt_le_sqrt huv
      _ = 2 * Real.sqrt v := by rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  have hn0 : 0 < Real.sqrt ((n : ℝ) + 1) := by positivity
  have hb1 : 1 ≤ Real.sqrt ((b : ℝ) + 1) := Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) b])
  by_cases hsmall : n ≤ 2 * b
  · have cardBound := Finset.card_le_univ (exceptionalResidues n d)
    have hfrac : ((exceptionalResidues n d).card : ℝ) / (2 : ℝ)^n ≤ 1 := by
      apply (div_le_one (by positivity)).2
      exact_mod_cast (by simpa using cardBound : (exceptionalResidues n d).card ≤ 2 ^ n)
    apply hfrac.trans ((le_div_iff₀ hn0).2 ?_)
    have hnle : (n : ℝ) + 1 ≤ 4 * ((b : ℝ) + 1) := by exact_mod_cast (by omega : n+1 ≤ 4*(b+1))
    have hs := hroot hnle
    have hc : 2 ≤ 70 * (C + 1) := by linarith
    simpa only [one_mul] using hs.trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))
  · let t := n - b
    have ht : 1 ≤ t := by dsimp [t]; omega
    have hnt : n = b + t := by dsimp [t]; omega
    have ht0 : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast ht)
    have hnum : Real.sqrt (b : ℝ) + 34 ≤ 35 * Real.sqrt ((b : ℝ) + 1) := by
      have hle := Real.sqrt_le_sqrt (show (b : ℝ) ≤ b + 1 by linarith)
      linarith
    have hnle : (n : ℝ) + 1 ≤ 4 * t := by exact_mod_cast (by omega : n+1 ≤ 4*t)
    have hden := hroot hnle
    have hbase := h d.natAbs d le_rfl t ht
    change ((exceptionalResidues (b + t) d).card : ℝ) / (2 : ℝ) ^ (b + t) ≤ _ at hbase
    rw [← hnt] at hbase
    apply hbase.trans ((div_le_div_iff₀ ht0 hn0).2 ?_)
    change C * (Real.sqrt (b : ℝ) + 34) * Real.sqrt ((n : ℝ) + 1) ≤
      70 * (C + 1) * Real.sqrt ((b : ℝ) + 1) * Real.sqrt (t : ℝ)
    calc
      _ ≤ (C * (35 * Real.sqrt ((b : ℝ) + 1))) * (2 * Real.sqrt (t : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hnum hC.le) hden (Real.sqrt_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg (Real.sqrt_nonneg ((b : ℝ) + 1)) (Real.sqrt_nonneg (t : ℝ))]

#print axioms PetojevicTamura.OriginalBridge.state_tail
#print axioms PetojevicTamura.ResidueCorrespondence.mem_exceptionalResidues_iff
#print axioms fixedShift19683
#print axioms allShiftsExplicit
#print axioms allHorizons

end Numlogic.SynchronizationAudit
