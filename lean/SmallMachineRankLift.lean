import SmallMachineRankShadow

/-!
# Lifting the shadow of a negative integer

When the current input and the magnitude of the shadow sum to an even
number, they have the same parity. Their two additive corrections then
cancel. Keeping an identity for the sum avoids truncated subtraction at
every intermediate tick.
-/

namespace SmallMachineRank
open SmallMachineFiveArithmetic

theorem mag_bound (c t : Nat) : mag c t ≤ c * 2^t := by
  induction t with
  | zero =>
    change c ≤ c * 2^0
    simp
  | succ t ih =>
    rw [mag_succ, shadow, Nat.pow_succ, ← Nat.mul_assoc]
    split <;> omega

theorem odds_le (c t : Nat) : odds c t ≤ t := by
  induction t with
  | zero => exact Nat.le_refl 0
  | succ t ih =>
    rw [odds]
    omega

private theorem split_step {x c y : Nat} (hc : 0 < c) (eq : x + c = y * 2) :
    rule false x + shadow c = 3^(c % 2) * y := by
  rw [shadow]
  rcases Nat.mod_two_eq_zero_or_one c with h|h
  · rw [if_pos h,h,Nat.pow_zero,Nat.one_mul,show x = 2*(x/2) by omega,even]
    omega
  rw [if_neg (by omega),h,Nat.pow_one,show x = 2*(x/2)+1 by omega,shortcut]
  omega

theorem lift_shadow_sum {H W c t : Nat} (hH : 0 < H) (hc : 0 < c)
    (small : c < 2^W) (time : t ≤ W) :
    Nat.repeat (rule false) t (H * 2^W - c) + mag c t =
      (3^odds c t * H) * 2^(W-t) := by
  induction t with
  | zero =>
    change H * 2^W - c + c = (3^0 * H) * 2^(W-0)
    have lo : 2^W ≤ H * 2^W := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2^W) (show 1 ≤ H from hH)
    rw [Nat.pow_zero,Nat.one_mul,Nat.sub_zero,Nat.sub_add_cancel (by omega)]
  | succ t ih =>
    have prev := ih (by omega)
    rw [show W-t = W-(t+1)+1 by omega,Nat.pow_succ,← Nat.mul_assoc] at prev
    rw [Nat.repeat,mag_succ,split_step (mag_pos hc t) prev,odds,Nat.pow_add]
    ac_rfl

theorem lift_shadow {H W c t : Nat} (hH : 0 < H) (hc : 0 < c)
    (small : c < 2^W) (time : t ≤ W) :
    Nat.repeat (rule false) t (H * 2^W - c) = (3^odds c t * H) * 2^(W-t) - mag c t := by
  rw [← lift_shadow_sum hH hc small time, Nat.add_sub_cancel]

end SmallMachineRank
