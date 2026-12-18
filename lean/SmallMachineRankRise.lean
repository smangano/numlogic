import SmallMachineRankLift
import SmallMachineRankNear
import SmallMachineRankDelay

/-!
# Forced return to a long run of ones

Fix a power of three H and a positive deficit c. All sufficiently long
words H * 2^W - c have an excursion ending just below a power of two.
The time is chosen *before* W, using the negative shadow and the binary
prefix theorem for powers of three. We leave spare ones to absorb any
bounded delay in the next comparison.
-/
namespace SmallMachineRank
open SmallMachineRegular SmallMachineFiveArithmetic SmallMachineU

/-- Split the allowed relative error between the two deficits. -/
private theorem combine_errors {l s v a Q : Nat}
    (close : (2^l - 3^s) * 2^(Q+1) ≤ 2^l)
    (tiny : a * 2^(Q+1) ≤ 2^v) :
    ((2^l-3^s) * 2^v + a) * 2^Q ≤ 2^(l+v) := by
  have left : (2^l-3^s) * 2^v * 2^(Q+1) ≤ 2^(l+v) := by
    rw [Nat.mul_right_comm,Nat.pow_add 2 l]
    exact Nat.mul_le_mul_right _ close
  have right := Nat.le_trans tiny
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show v ≤ l+v by omega))
  rw [Nat.pow_succ,← Nat.mul_assoc] at left right
  rw [Nat.add_mul]
  omega

/-- A fixed-width high part costs at most two bits per factor of three. -/
private theorem head_width (j W c : Nat) (hc : 0 < c) :
    width (3^j * 2^W - c) ≤ 2*j + W := by
  rw [← mersenne_width_input (2*j+W)]
  apply width_mono
  rw [Nat.pow_add,Nat.pow_mul]
  have := Nat.mul_le_mul_right (2^W) (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) j)
  omega

/-- Choose a shadow time where both the gain and the prefix are good. -/
private theorem appointment (j c A Q : Nat) (hc : 0 < c) :
    ∃ t l : Nat, 0 < t ∧ A+t < l ∧ 3^(odds c t+j) < 2^l ∧
      (2^l - 3^(odds c t+j)) * 2^(Q+1) ≤ 2^l := by
  obtain ⟨N,late⟩ := shadow_growth hc (2^A)
  obtain ⟨s,l,big,lt,close⟩ := near_power (Q+1) (N+j+1)
  obtain ⟨t,eq,gain⟩ := late (s-j) (by omega)
  have := odds_le c t
  refine ⟨t,l,by omega,?_,?_⟩
  · apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.le_trans gain
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le s j))) lt
  · rw [show odds c t + j = s by omega]
    exact ⟨lt,close⟩

/-- At time t the orbit is wider than the seed by at least Q bits.
The entire comparison segment, even after a further Q ticks, avoids 1. -/
def Rise (Q x : Nat) : Prop :=
  0 < x ∧ ∃ t w b : Nat, 0 < t ∧ 0 < b ∧
    Nat.repeat (rule false) t x = 2^w-b ∧ b * 2^Q ≤ 2^w ∧
    width x + Q ≤ w ∧ t + Q + 3 ≤ w

theorem eventual_rise (j c Q : Nat) (hc : 0 < c) :
    ∃ N : Nat, ∀ W : Nat, N ≤ W → Rise Q (3^j * 2^W - c) := by
  obtain ⟨t,l,ht,wide,lt,close⟩ := appointment j c (2*j+Q+3) Q hc
  refine ⟨t+c+mag c t+(Q+1),?_⟩
  intro W large
  have elapsed : t ≤ W := by omega
  have small : c < 2^W := Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  have pos : 0 < 3^j * 2^W - c := by
    have := Nat.mul_le_mul_right (2^W) (show 1 ≤ 3^j from Nat.pow_pos (by decide))
    rw [Nat.one_mul] at this
    omega
  have tiny : mag c t * 2^(Q+1) ≤ 2^(W-t) := by
    apply Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.le_of_lt (Nat.lt_two_pow_self (n:=mag c t))))
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨pos,t,l+(W-t),(2^l-3^(odds c t+j))*2^(W-t)+mag c t,ht,
    Nat.add_pos_right _ (mag_pos hc t),?_,combine_errors close tiny,?_,by omega⟩
  · rw [lift_shadow (Nat.pow_pos (by decide)) hc small elapsed,← Nat.pow_add,
        Nat.pow_add 2 l,Nat.sub_mul,Nat.sub_add_eq]
    have := Nat.mul_le_mul_right (2^(W-t)) (Nat.le_of_lt lt)
    omega
  · have := head_width j W c hc
    omega

end SmallMachineRank
