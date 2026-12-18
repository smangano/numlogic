import SmallMachineRankMinusLift
import CollatzPowerPrefixes

/-!
# Excursions just above a power of two for the positive 3x−1 map

Start from 3^j * 2^W + c. The low part c follows the same positive
map. Choose a time independently of W when the multiplier is large
and the high part starts with a one followed by many zeros. For
every sufficiently large W those zeros lie beyond the original word.
-/

namespace SmallMachineRank.Minus
open SmallMachineRegular SmallMachineU

/-- Request a one followed by q zeros. The strict upper bound ensures
that a later splice can retain all q zeros. -/
theorem near_power_above (q N : Nat) :
    ∃ s l : Nat, N ≤ s ∧ 2^l ≤ 3^s ∧ (3^s - 2^l) * 2^q < 2^l := by
  obtain ⟨s,u,late,_,bin⟩ :=
    CollatzPowerPrefixes.arbitrary_prefix (2^q) N (Nat.two_pow_pos _)
  have bot := Nat.div_mul_le_self (3^s) (2^(u+1))
  rw [bin] at bot
  have top : 3^s < (2^q+1)*2^(u+1) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp
    rw [bin]
    omega
  rw [Nat.succ_mul] at top
  refine ⟨s,q+(u+1),late,?_⟩
  rw [Nat.pow_add]
  refine ⟨bot,?_⟩
  rw [Nat.mul_comm _ (2^q)]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)

/-- Share the zero margin between the excess of the high part and
the small positive orbit added back at the bottom. -/
private theorem combine_errors {l s v a Q : Nat}
    (close : (3^s - 2^l) * 2^(Q+1) < 2^l)
    (tiny : a * 2^(Q+1) ≤ 2^v) :
    ((3^s-2^l) * 2^v + a) * 2^Q < 2^(l+v) := by
  have left : (3^s-2^l) * 2^v * 2^(Q+1) < 2^(l+v) := by
    rw [Nat.mul_right_comm,Nat.pow_add 2 l]
    exact Nat.mul_lt_mul_of_pos_right close (Nat.two_pow_pos _)
  have right := Nat.le_trans tiny
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show v ≤ l+v by omega))
  rw [Nat.pow_succ,← Nat.mul_assoc] at left right
  rw [Nat.add_mul]
  omega

private theorem head_width (j W c : Nat) (small : c < 2^W) :
    width (3^j * 2^W + c) ≤ 2*j + W + 1 := by
  rw [← mersenne_width_input (2*j+W+1)]
  apply width_mono
  rw [Nat.pow_succ,Nat.pow_add,Nat.pow_mul]
  have := Nat.mul_le_mul_right (2^W) (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) j)
  have := Nat.le_mul_of_pos_left (2^W) (Nat.pow_pos (by decide : 0 < 3) (n:=j))
  omega

/-- Choose an odd count late enough for the required gain and with
the prescribed prefix. One extra bit pays for rounding down to 2^l. -/
private theorem appointment (j c A Q : Nat) (hc : 0 < c) :
    ∃ t l : Nat, 0 < t ∧ A+t < l ∧ 2^l ≤ 3^(odds c t+j) ∧
      (3^(odds c t+j) - 2^l) * 2^(Q+1) < 2^l := by
  obtain ⟨N,late⟩ := shadow_growth hc (2^(A+1))
  obtain ⟨s,l,big,base,close⟩ := near_power_above (Q+1) (N+j+1)
  obtain ⟨t,eq,gain⟩ := late (s-j) (by omega)
  have := odds_le c t
  refine ⟨t,l,by omega,?_,?_⟩
  · have low : 2^(A+1+t) ≤ 3^s := by
      rw [Nat.pow_add]
      exact Nat.le_trans gain (Nat.pow_le_pow_right (by decide) (Nat.sub_le s j))
    have less : 3^s - 2^l < 2^l :=
      Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) close
    have high : 3^s < 2^(l+1) := by rw [Nat.pow_succ]; omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt low high)
    omega
  · rw [show odds c t + j = s by omega]
    exact ⟨base,close⟩

def Rise (Q x : Nat) : Prop :=
  0 < x ∧ ∃ t w b : Nat, 0 < t ∧ 0 < b ∧
    mag x t = 2^w+b ∧ b * 2^Q < 2^w ∧
    width x + Q ≤ w ∧ t + Q + 3 ≤ w

/-- The same excursion condition holds for all large W, so no control
on the period of the comparator's loop is needed. -/
theorem eventual_rise (j c Q : Nat) (hc : 0 < c) :
    ∃ N : Nat, ∀ W : Nat, N ≤ W → Rise Q (3^j * 2^W + c) := by
  obtain ⟨t,l,ht,wide,base,close⟩ := appointment j c (2*j+Q+3) Q hc
  refine ⟨t+c+mag c t+(Q+1),?_⟩
  intro W large
  have elapsed : t ≤ W := by omega
  have small : c < 2^W := Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  have tiny : mag c t * 2^(Q+1) ≤ 2^(W-t) := by
    apply Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.le_of_lt (Nat.lt_two_pow_self (n:=mag c t))))
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨Nat.add_pos_right _ hc,t,l+(W-t),(3^(odds c t+j)-2^l)*2^(W-t)+mag c t,ht,
    Nat.add_pos_right _ (mag_pos hc t),?_,combine_errors close tiny,?_,by omega⟩
  · rw [lift hc elapsed,← Nat.pow_add,Nat.pow_add 2 l,Nat.sub_mul]
    have := Nat.mul_le_mul_right (2^(W-t)) base
    omega
  · have := head_width j W c small
    omega

end SmallMachineRank.Minus
