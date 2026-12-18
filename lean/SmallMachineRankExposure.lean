import SmallMachineRankMarker
import SmallMachineRankLift
import SmallMachineRankDelay

/-!
# From the multiplier to exposed binary digits

The first input is between four and six times Q bits wide. On the
chosen range of ticks, the high part of the second input is exactly
H·3^s−1. We keep both bins P and P+1 when passing back to H·3^s.
This handles a borrow at a prefix boundary without any genericity
assumption on the binary digits.
-/
namespace SmallMachineRank.Low
open SmallMachineRegular SmallMachineU SmallMachineFiveArithmetic

theorem seed_width {H V c C Q : Nat} (hH : 0 < H) (capH : H ≤ C)
    (hc : 0 < c) (capc : c ≤ C) (large : 2*C ≤ Q)
    (lo : 5*Q ≤ V) (hi : V ≤ 5*Q+C) :
    4*Q ≤ width (H*2^V-c) ∧ width (H*2^V-c) ≤ V+C ∧ V+C ≤ 6*Q := by
  refine ⟨?_,?_,by omega⟩
  · rw [← mersenne_width_input (4*Q)]
    apply width_mono
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4*Q+1 ≤ V by omega)
    rw [Nat.pow_succ] at h
    have := Nat.le_mul_of_pos_left (2^V) hH
    have := Nat.lt_two_pow_self (n:=4*Q)
    omega
  · rw [← mersenne_width_input (V+C)]
    apply width_mono
    rw [Nat.add_comm,Nat.pow_add]
    have := Nat.mul_le_mul_right (2^V) (Nat.le_trans capH (Nat.le_of_lt Nat.lt_two_pow_self))
    omega

/-- Take the leading d+1 bits of n. The threshold ensures that
the remaining exponent v can be required to be at least u. -/
private theorem normalize {d u n : Nat} (large : 2^d * 2^u ≤ n) :
    ∃ p v : Nat, 2^d ≤ p ∧ p < 2*2^d ∧ u ≤ v ∧
      p * 2^v ≤ n ∧ n < (p+1)*2^v := by
  rw [← Nat.pow_add] at large
  have pos : 0 < n := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) large
  have low := Nat.log2_self_le (Nat.ne_of_gt pos)
  have high := Nat.lt_log2_self (n:=n)
  have floor : d+u < n.log2+1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_le_of_lt large high)
  let v := n.log2-d
  have eq : n.log2 = d+v := by unfold v; omega
  rw [eq,Nat.pow_add] at low
  rw [eq,Nat.pow_succ',Nat.pow_add,← Nat.mul_assoc] at high
  refine ⟨n/2^v,v,(Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mpr low,
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos v)).mpr high,by omega,Nat.div_mul_le_self _ _,?_⟩
  rw [Nat.mul_comm]
  exact Nat.lt_mul_div_succ n (Nat.two_pow_pos _)

/-- A large gain puts the whole selected prefix beyond x. The pair
of inclusive inequalities for H·3^s deliberately allows equality at
the upper endpoint, so that a borrow can be handled by the next bin. -/
theorem exposure {H V c C Q d t x : Nat} (hH : 0 < H) (hc : 0 < c)
    (cap : c ≤ C) (large : 2*C ≤ Q) (lo : 5*Q ≤ V) (time : t ≤ 2*Q)
    (sx : x = H*2^V-c) (wx : width x ≤ V+C)
    (gain : 2^C * 2^d * 2^t < 3^odds c t) :
    ∃ p v : Nat, 2^d ≤ p ∧ p < 2*2^d ∧
      p * 2^v ≤ H * 3^odds c t ∧ H * 3^odds c t ≤ (p+1) * 2^v ∧
      width x ≤ v + (V-t) ∧
      p * 2^(v+(V-t)) ≤ Nat.repeat (rule false) t x ∧
      Nat.repeat (rule false) t x < (p+1) * 2^(v+(V-t)) := by
  have tiny : c < 2^C := Nat.lt_of_le_of_lt cap Nat.lt_two_pow_self
  have sm : mag c t < 2^(V-t) := by
    apply Nat.lt_of_le_of_lt (mag_bound _ _)
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right tiny (Nat.two_pow_pos t))
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have orbit := lift_shadow_sum hH hc
    (Nat.lt_of_lt_of_le tiny (Nat.pow_le_pow_right (by decide) (by omega : C ≤ V)))
    (by omega : t ≤ V)
  rw [← sx,Nat.mul_comm (3^odds c t)] at orbit
  have floor : 2^d * 2^(C+t) ≤ H*3^odds c t-1 := by
    rw [Nat.pow_add,← Nat.mul_assoc,Nat.mul_comm (2^d)]
    have := Nat.le_mul_of_pos_left (3^odds c t) hH
    omega
  obtain ⟨p,v,lp,hp,lv,bot,top⟩ := normalize floor
  have l : p*2^v+1 ≤ H*3^odds c t := by have := Nat.mul_pos hH (Nat.pow_pos (by decide : 0 < 3) (n:=odds c t)); omega
  have h : H*3^odds c t ≤ (p+1)*2^v := by omega
  refine ⟨p,v,lp,hp,by omega,h,by omega,?_⟩
  have a := Nat.mul_le_mul_right (2^(V-t)) l
  have b := Nat.mul_le_mul_right (2^(V-t)) h
  rw [Nat.succ_mul] at a
  have := mag_pos hc t
  rw [Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
  omega

end SmallMachineRank.Low
