import LevelTwoBits

/-!
# A prescribed leading run implies the original near-power inequality

A loss of three digits allows the normalized mantissa to range across
the full cell specified by the remaining digits of the prescribed word.
-/

namespace SmallMachineRank.OrbitMarker
open SmallMachineRegular (width)
open SmallMachineU.EnvelopeLower

private lemma lower {H a : ℕ} {p : List Bool}
    (word : bits H = p ++ List.replicate a true) :
    (2^a-1)*2^p.length ≤ H := by
  have eq : H / 2^p.length % 2^a = 2^a-1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,Nat.testBit_div_two_pow]
    by_cases lt : i < a
    · have hi : p.length+i < (bits H).length := by
        rw [word,List.length_append,List.length_replicate]
        omega
      have h : (bits H)[p.length+i] = true := by
        rw [List.getElem_of_eq word]
        rw [List.getElem_append_right (by omega)]
        simp
      simp [bits] at h
      rw [Nat.add_comm i p.length,h]; simp [lt]
    · simp [lt]
  exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp
    (eq ▸ Nat.mod_le (H / 2^p.length) (2^a))

theorem precision {H a Z U : ℕ} {p : List Bool} (ha : 3 ≤ a)
    (word : bits H = p ++ List.replicate a true)
    (hi : (4*H+1)*Z < 4*(2^width H)*U) :
    (4*2^(a-3))*Z < (4*2^(a-3)+1)*U := by
  let K := 4*2^(a-3)
  have kp : 0 < K := by unfold K; positivity
  have scale : 2^a = 2*K := by
    calc
      _ = 2^(3+(a-3)) := by rw [Nat.add_sub_of_le ha]
      _ = _ := by rw [pow_add]; unfold K; ring
  have lo := lower word
  have wk : 2^width H = 2^a * 2^p.length := by
    rw [← bits_length,word,List.length_append,List.length_replicate,Nat.add_comm,pow_add]
  have lead : K * 2^p.length ≤ H :=
    (Nat.mul_le_mul_right _ (show K ≤ 2^a-1 by omega)).trans lo
  have gap : 4 * 2^width H ≤ (4*H+1) + 4*2^p.length := by
    rw [Nat.sub_mul,Nat.one_mul] at lo
    rw [wk]
    omega
  have bound : K * (4 * 2^width H) ≤ (K+1)*(4*H+1) := by
    apply (Nat.mul_le_mul_left K gap).trans
    rw [Nat.mul_add,Nat.succ_mul K]
    rw [Nat.mul_left_comm K 4]
    omega
  change K*Z < (K+1)*U
  apply Nat.lt_of_mul_lt_mul_left (a := 4*H+1)
  rw [← Nat.mul_assoc,Nat.mul_comm (4*H+1) K,Nat.mul_assoc K]
  apply (Nat.mul_lt_mul_of_pos_left hi kp).trans_le
  rw [← Nat.mul_assoc K _ U,← Nat.mul_assoc (4*H+1) _ U,Nat.mul_comm (4*H+1) (K+1)]
  exact Nat.mul_le_mul_right U bound

end SmallMachineRank.OrbitMarker
