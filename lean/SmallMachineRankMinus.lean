import SmallMachineRankMinusBarrier
import SmallMachineRankMinusHigh

/-!
# Failed ranking windows away from short cycles

The map on positive integers is x/2 for even x and (3x−1)/2 for odd x.
A failure can be required to avoid every cycle of period at most L,
even when L is chosen separately from the comparison horizon r.
-/

namespace SmallMachineRank.Minus

/-- For each cutoff and horizon the whole segment stays above the
cutoff and none of the later terms ranks below the initial seed. -/
theorem failed_window {R : Rel} (reg : Regular R ∨ RegularHigh R) (tr : Trans R)
    (wf : WellFounded (Edge R)) (B r : Nat) :
    ∃ x, (∀ i, i ≤ r → B < mag x i) ∧
      (∀ d, 0 < d → d ≤ r → ¬R x (mag x d)) := by
  apply Classical.byContradiction
  intro none
  suffices delay : DelayedAbove shadow R (r+1) B by
    rcases reg with lo | hi
    · exact no_regular_above lo tr wf delay
    · exact no_high_delayed hi tr wf delay
  intro x safe
  apply Classical.byContradiction
  intro bad
  exact none ⟨x,fun i hi => safe i (by omega),
    fun d hd small less => bad ⟨d,hd,by omega,less⟩⟩

/-- The lost additive term after clearing denominators is at most
3^t − 2^t. The upper bound is attained on a run of odd steps. -/
private theorem offset_bound (x t : Nat) :
    3^odds x t * x + 2^t ≤ 2^t * mag x t + 3^t := by
  induction t with
  | zero => simp [mag,Nat.repeat,odds]
  | succ t ih =>
    have p : 2^t ≤ 3^t := Nat.pow_le_pow_left (by decide) t
    rw [odds,Nat.pow_add,Nat.pow_succ,Nat.pow_succ,Nat.mul_right_comm (3^odds x t)]
    rcases Nat.mod_two_eq_zero_or_one (mag x t) with h|h
    · have half : 2 * mag x (t+1) = mag x t := by rw [mag_succ,shadow,if_pos h]; omega
      rw [h,Nat.pow_zero,Nat.mul_one,Nat.mul_assoc (2^t) 2,half]
      omega
    · have step : 2 * mag x (t+1) + 1 = 3 * mag x t := by
        rw [mag_succ,shadow,if_neg (by omega)]
        omega
      have eq := congrArg (fun n => 2^t*n) step
      dsimp only at eq
      rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_left_comm (2^t) 3] at eq
      rw [h,Nat.pow_one]
      omega

/-- A return in t > 0 ticks forces a small starting value. -/
theorem return_bound {x t : Nat} (hx : 0 < x) (ht : 0 < t) (ret : mag x t = x) :
    x + 2^t ≤ 3^t := by
  have odd (n : Nat) : 3^n % 2 = 1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
  have even : 2^t % 2 = 0 := by
    cases t with
    | zero => omega
    | succ t => rw [Nat.pow_succ,Nat.mul_mod_left]
  have lower := shadow_bound x t
  rw [ret,Nat.mul_comm x] at lower
  have lt : 2^t < 3^odds x t := by
    have := Nat.le_of_mul_le_mul_right lower hx
    have := odd (odds x t)
    omega
  have err := offset_bound x t
  rw [ret] at err
  have gap := Nat.mul_le_mul_right x lt
  rw [Nat.succ_mul] at gap
  omega

/-- Even after specifying an arbitrary period limit L, all the terms
can be kept off every cycle of period at most L and pairwise distinct. -/
theorem failed_away_from_cycles {R : Rel} (reg : Regular R ∨ RegularHigh R) (tr : Trans R)
    (wf : WellFounded (Edge R)) (B r L : Nat) :
    ∃ x, (∀ i, i ≤ r → B < mag x i) ∧
      (∀ d, 0 < d → d ≤ r → ¬R x (mag x d)) ∧
      (∀ i j, i < j → j ≤ r → mag x i ≠ mag x j) ∧
      (∀ i, i ≤ r → ∀ t, 0 < t → t ≤ L → mag (mag x i) t ≠ mag x i) := by
  obtain ⟨x,high,fail⟩ := failed_window reg tr wf (max B (3^(max r L))) r
  have avoid (i : Nat) (hi : i ≤ r) (t : Nat) (ht : 0 < t) (cap : t ≤ max r L) :
      mag (mag x i) t ≠ mag x i := by
    intro ret
    have big : 3^(max r L) < mag x i :=
      Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (high i hi)
    have bound := return_bound (Nat.lt_trans (Nat.pow_pos (by decide : 0 < 3)) big) ht ret
    exact Nat.not_le_of_gt big (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans bound (Nat.pow_le_pow_right (by decide) cap)))
  refine ⟨x,fun i hi => Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (high i hi), fail,?_,
    fun i hi t ht cap => avoid i hi t ht (by omega)⟩
  intro i j ij jr eq
  apply avoid i (by omega) (j-i) (by omega) (by omega)
  unfold mag
  rw [← repeat_add, Nat.add_sub_of_le (by omega : i ≤ j)]
  exact eq.symm

end SmallMachineRank.Minus
