import SmallMachineRankDelay
import SmallMachineRankLift
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

/-!
# Counting the ticks at which a negative shadow has small gain

For m_t = −T^t(−c) and gain g_t = 3^(s_t)/2^t, both branches decrease
(4m_t−1)/g_t by exactly 1/g_t. Thus the small-gain ticks have a uniform
cardinality bound, even if the shadow never visits a cycle.
-/
namespace SmallMachineRank.Low
open Finset

def inverseGain (c t : ℕ) : ℚ := 2^t / 3^odds c t

def credit (c t : ℕ) : ℚ := (4 * (mag c t : ℚ) - 1) * inverseGain c t

theorem reciprocal_step {c : ℕ} (hc : 0 < c) (t : ℕ) :
    credit c t - credit c (t+1) = inverseGain c t := by
  have := mag_pos hc t
  rcases Nat.mod_two_eq_zero_or_one (mag c t) with h|h
  · have e : 2 * mag c (t+1) = mag c t := by rw [mag_succ,shadow,if_pos h]; omega
    have eq : 2 * (mag c (t+1) : ℚ) = mag c t := by exact_mod_cast e
    unfold credit inverseGain
    rw [odds,h,pow_succ,← eq]
    ring
  · have e : 2 * mag c (t+1) + 1 = 3 * mag c t := by
      rw [mag_succ,shadow,if_neg (by omega)]
      omega
    have eq : 2 * (mag c (t+1) : ℚ) + 1 = 3 * mag c t := by exact_mod_cast e
    unfold credit inverseGain
    rw [odds,h,pow_succ,pow_succ (3 : ℚ)]
    field_simp
    linarith

theorem reciprocal_identity {c : ℕ} (hc : 0 < c) (T : ℕ) :
    ∑ t ∈ range T, inverseGain c t = 4 * (c : ℚ) - 1 - credit c T := by
  simp_rw [← reciprocal_step hc]
  rw [sum_range_sub']
  have start : credit c 0 = 4 * (c : ℚ) - 1 := by simp [credit,inverseGain,mag,Nat.repeat,odds]
  rw [start]

theorem reciprocal_sum {c : ℕ} (hc : 0 < c) (T : ℕ) :
    ∑ t ∈ range T, inverseGain c t < 4 * (c : ℚ) - 1 := by
  rw [reciprocal_identity hc]
  have m : (1 : ℚ) ≤ mag c T := by exact_mod_cast mag_pos hc T
  have pos : 0 < credit c T := mul_pos (by linarith) (by unfold inverseGain; exact div_pos (by positivity) (by positivity))
  linarith

/-- Replace the exceptional ticks by their odd counts. Any number of
even pauses at the same count costs only one element of this set. -/
theorem small_counts (c A T : ℕ) (hc : 0 < c) :
    ∃ E : Finset ℕ, E.card ≤ 4*c*A ∧
      ∀ t, t < T → odds c t ∉ E → A * 2^t < 3^odds c t := by
  let F := (range T).filter (fun t => 3^odds c t ≤ A * 2^t)
  refine ⟨F.image (odds c), ?_, ?_⟩
  · apply le_trans card_image_le
    have bound : (F.card : ℚ) ≤ 4*(c : ℚ)*A := by
      calc
        _ = ∑ _t ∈ F, (1 : ℚ) := by simp
        _ ≤ ∑ t ∈ F, (A : ℚ) * inverseGain c t := by
          apply sum_le_sum
          intro t ht
          have e := (mem_filter.mp ht).2
          unfold inverseGain
          rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
          exact_mod_cast e
        _ ≤ ∑ t ∈ range T, (A : ℚ) * inverseGain c t :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; exact mul_nonneg (by positivity) (le_of_lt (div_pos (by positivity) (by positivity))))
        _ = (A : ℚ) * ∑ t ∈ range T, inverseGain c t := by rw [mul_sum]
        _ ≤ _ := by
          rw [mul_comm (4 * (c : ℚ))]
          exact mul_le_mul_of_nonneg_left (by linarith [reciprocal_sum hc T]) (by positivity)
    exact_mod_cast bound
  · intro t ht miss
    exact lt_of_not_ge (fun h => miss (mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_range.mpr ht,h⟩,rfl⟩))

end SmallMachineRank.Low
