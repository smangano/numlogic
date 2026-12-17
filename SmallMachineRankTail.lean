import SmallMachineRankLift
import SmallMachineRankDelay

/-!
# Following a lifted orbit beyond the common parity prefix

At tick V the shadow identity gives the actual state, but the next bit
need not agree with the shadow. Count the odd steps of this new state
directly. If there are p of them in k ticks, the affine error after
clearing denominators is at most 2^(k-p) * (3^p - 2^p).

The lifted seed follows the positive shortcut rule, including after tick V.
No condition on the parity word of the continuation is needed.
-/
namespace SmallMachineRank.Low
open SmallMachineFiveArithmetic

/-- Odd inputs among the first k shortcut ticks starting at y. -/
def tailOdds (y : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => tailOdds y k + Nat.repeat (rule false) k y % 2

/-- The numerator contributed by the additive ones in the odd branch. -/
def tailError (y : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if Nat.repeat (rule false) k y % 2 = 0 then tailError y k
           else 3 * tailError y k + 2^k

theorem tailOdds_le (y k : Nat) : tailOdds y k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih => rw [tailOdds]; omega

theorem tail_affine (y k : Nat) :
    2^k * Nat.repeat (rule false) k y = 3^tailOdds y k * y + tailError y k := by
  induction k with
  | zero => simp [Nat.repeat,tailOdds,tailError]
  | succ k ih =>
    let z := Nat.repeat (rule false) k y
    change 2^(k+1) * rule false z = _
    rw [tailOdds,tailError,Nat.pow_succ,Nat.mul_assoc]
    rcases Nat.mod_two_eq_zero_or_one z with h|h
    · have half : 2 * rule false z = z := by
        rw [show z = 2*(z/2) by omega,even]
      rw [if_pos h,h,Nat.add_zero,half]
      exact ih
    · have step : 2 * rule false z = 3*z + 1 := by
        rw [show z = 2*(z/2)+1 by omega,shortcut]
        omega
      rw [if_neg (by change z % 2 ≠ 0; omega),h,Nat.pow_succ,step,Nat.mul_add,
        Nat.mul_one,Nat.mul_left_comm (2^k) 3,Nat.mul_right_comm (3^tailOdds y k)]
      change 2^k * z = _ at ih
      omega

/-- For fixed k and p the largest offset comes from putting all p odd
ticks last. Writing the inequality this way avoids natural subtraction
of two powers. -/
theorem tail_error_sharp (y k : Nat) :
    tailError y k + 2^k ≤ 3^tailOdds y k * 2^(k-tailOdds y k) := by
  induction k with
  | zero => simp [tailOdds,tailError]
  | succ k ih =>
    rw [tailOdds,tailError,Nat.pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (Nat.repeat (rule false) k y) with h|h
    · have le := tailOdds_le y k
      rw [if_pos h,h,Nat.add_zero,
          show k+1-tailOdds y k = k-tailOdds y k+1 by omega,
          Nat.pow_succ,← Nat.mul_assoc]
      omega
    · rw [if_neg (by omega),h,Nat.add_sub_add_right,Nat.pow_succ,
          Nat.mul_right_comm (3^tailOdds y k)]
      omega

/-- Two convenient bounds that do not involve the difference k-p. -/
theorem tail_error_bounds (y k : Nat) :
    tailError y k ≤ 3^k - 2^k ∧
    tailError y k ≤ 3^tailOdds y k * (2^k - 1) := by
  have sharp := tail_error_sharp y k
  have le := tailOdds_le y k
  constructor
  · have bound := Nat.mul_le_mul_left (3^tailOdds y k)
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (k-tailOdds y k))
    rw [← Nat.pow_add,Nat.add_sub_of_le le] at bound
    omega
  · rcases Nat.eq_zero_or_pos (tailOdds y k) with h|h
    · rw [h,Nat.pow_zero,Nat.one_mul,Nat.sub_zero] at sharp
      omega
    have lt := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show k-tailOdds y k+1 ≤ k by omega)
    rw [Nat.pow_succ] at lt
    have := Nat.two_pow_pos (k-tailOdds y k)
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) sharp)
      (Nat.mul_le_mul_left _ (by omega))

/-- At the end of the lift the magnitude is subtracted from the
principal term, so it appears on the left once scaled by 3^p. -/
theorem tail_lift_sum {H c V : Nat} (hH : 0 < H) (hc : 0 < c)
    (small : c < 2^V) (k : Nat) :
    let y := Nat.repeat (rule false) V (H * 2^V - c)
    2^k * Nat.repeat (rule false) (V+k) (H * 2^V - c) +
      3^tailOdds y k * mag c V = H * 3^(odds c V + tailOdds y k) + tailError y k := by
  intro y
  have lift := lift_shadow_sum hH hc small (Nat.le_refl V)
  rw [Nat.sub_self,Nat.pow_zero,Nat.mul_one] at lift
  change y + mag c V = _ at lift
  rw [repeat_add,tail_affine y k,Nat.add_right_comm,← Nat.mul_add,lift,Nat.pow_add]
  ac_rfl

/-- After the reference magnitude reaches 1, every further input
to the minus rule equals 1 and is counted as odd. -/
theorem shadow_stays_one {c h V : Nat} (hit : mag c h = 1) (le : h ≤ V) :
    mag c V = 1 ∧ odds c V = odds c h + (V-h) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction n with
  | zero => simp [hit]
  | succ n ih =>
    rw [← Nat.add_assoc,mag_succ,odds,ih.1,ih.2]
    exact ⟨by decide,by omega⟩

/-- A preperiodic offset fixes the principal exponent at the end
of the lift. Only the count p of subsequent odd inputs is unknown. -/
theorem tail_after_one {H c h V : Nat} (hH : 0 < H) (hc : 0 < c)
    (small : c < 2^V) (hit : mag c h = 1) (le : h ≤ V) (k : Nat) :
    ∃ p E : Nat, p ≤ k ∧ E + 2^k ≤ 3^p * 2^(k-p) ∧
      2^k * Nat.repeat (rule false) (V+k) (H * 2^V - c) + 3^p =
        H * 3^(odds c h + (V-h) + p) + E := by
  let y := Nat.repeat (rule false) V (H * 2^V - c)
  refine ⟨tailOdds y k,tailError y k,tailOdds_le y k,tail_error_sharp y k,?_⟩
  obtain ⟨one,count⟩ := shadow_stays_one hit le
  simpa only [one,count,Nat.mul_one] using tail_lift_sum hH hc small k

private theorem adjacent {a b d : Nat} (pos : 0 < d) (le : a ≤ b + d) :
    a/d ≤ b/d + 1 := by
  have h := Nat.div_le_div_right le (c:=d)
  rwa [Nat.add_div_right _ pos] at h

/-- After discarding b low bits, the true orbit and the principal
term differ by at most one bin. The condition on b is independent of
the continuation. Both neighbors are kept to allow either sign of
the net correction. -/
theorem tail_bins {H c h V k b : Nat} (hH : 0 < H) (hc : 0 < c)
    (small : c < 2^V) (hit : mag c h = 1) (le : h ≤ V)
    (scale : 3^k ≤ 2^(k+b)) :
    ∃ p : Nat, p ≤ k ∧
      let actual := Nat.repeat (rule false) (V+k) (H * 2^V - c) / 2^b
      let approx := H * 3^(odds c h + (V-h) + p) / 2^(k+b)
      actual ≤ approx + 1 ∧ approx ≤ actual + 1 := by
  obtain ⟨p,E,hp,err,eq⟩ := tail_after_one hH hc small hit le k
  have bound := Nat.mul_le_mul_left (3^p)
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (k-p))
  rw [← Nat.pow_add,Nat.add_sub_of_le hp] at bound
  have hE : E ≤ 2^(k+b) := Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans err (Nat.le_trans bound scale))
  have hP := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 3) hp) scale
  have cancel (n : Nat) : (2^k * n) / 2^(k+b) = n / 2^b := by
    rw [Nat.pow_add,← Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
  refine ⟨p,hp,?_⟩
  dsimp only
  rw [← cancel]
  constructor
  · apply adjacent (Nat.two_pow_pos _)
    exact Nat.le_trans (Nat.le_add_right _ _) (eq ▸ Nat.add_le_add_left hE _)
  · apply adjacent (Nat.two_pow_pos _)
    exact Nat.le_trans (Nat.le_add_right _ _) (eq.symm ▸ Nat.add_le_add_left hP _)

end SmallMachineRank.Low
