import SmallMachineRankLift
import SmallMachineRankDelay

/-!
# The positive shortcut 3x−1 map

Here `shadow` itself is the dynamics on positive inputs, and `mag c t`
is its t-th iterate. Two positive inputs differing by H times 2^W take
the same branches through W ticks. Neither input needs a signed encoding.
-/

namespace SmallMachineRank.Minus
open SmallMachineRegular

theorem unit : UnitChange shadow := by
  intro x
  by_cases z : x = 0
  · subst x; decide +kernel
  have bounds : x/2 ≤ shadow x ∧ shadow x ≤ 2*x := by
    unfold shadow
    split <;> omega
  have a := width_mono bounds.1
  have b := width_mono bounds.2
  rw [width.eq_1 (2*x),if_neg (by omega),show 2*x/2 = x by omega] at b
  have c : width x = width (x/2)+1 := by rw [width,if_neg z]
  omega

private theorem split_step {c : Nat} (hc : 0 < c) (y : Nat) :
    shadow (y*2+c) = 3^(c%2)*y + shadow c := by
  rcases Nat.mod_two_eq_zero_or_one c with h|h
  · rw [h,Nat.pow_zero,Nat.one_mul,shadow,shadow]
    split <;> omega
  rw [h,Nat.pow_one,shadow,shadow,if_neg (by omega),if_neg (by omega)]
  omega

/-- The plus sign keeps the lower copy of the orbit positive. -/
theorem lift {H W c t : Nat} (hc : 0 < c) (time : t ≤ W) :
    mag (H * 2^W + c) t = 3^odds c t * H * 2^(W-t) + mag c t := by
  induction t with
  | zero => simp [mag,odds,Nat.repeat]
  | succ t ih =>
    rw [mag_succ,ih (by omega),show W-t = W-(t+1)+1 by omega,
        Nat.pow_succ,← Nat.mul_assoc,split_step (mag_pos hc t),mag_succ,odds,
        Nat.pow_add]
    ac_rfl

end SmallMachineRank.Minus
