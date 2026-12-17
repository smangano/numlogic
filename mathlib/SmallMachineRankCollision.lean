import SmallMachineRankTickTransfer

/-!
# Two surviving seeds that coalesce at tick 34

The seeds differ by four. Every prefix of each parity word has
multiplicative factor at least one. Both whole words have 22 odd
ticks and agree on the endpoint, so a common shift of the two seeds
by a multiple of 2^34 preserves survival and the collision.
-/
namespace SmallMachineRank.Entropy
open SmallMachineRegular SmallMachineFiveArithmetic Low

/-- The smaller seed for the common high part t. -/
def collSeed (t : ℕ) : ℕ := 15231450875 + 2^34*t

private theorem coll_branch (a t : ℕ)
    (rise : ∀ j : Fin 35, 2^j.val ≤ 3^tailOdds a j.val)
    (last : Nat.repeat (rule false) 34 a = 27822043514 ∧ tailOdds a 34 = 22) :
    (∀ j ≤ 34, a + 2^34*t ≤ Nat.repeat (rule false) j (a + 2^34*t)) ∧
    Nat.repeat (rule false) 34 (a + 2^34*t) = 27822043514 + 31381059609*t := by
  have par := append_high a 34 t
  constructor
  · intro j hj
    have slope : 2^j ≤ 3^tailOdds a j := rise ⟨j,by omega⟩
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
    rw [tail_affine,(affine_data par j hj).1]
    exact (Nat.mul_le_mul_right _ slope).trans (Nat.le_add_right _ _)
  · apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 34)
    obtain ⟨odds,err⟩ := affine_data par 34 le_rfl
    rw [tail_affine,odds,err,Nat.mul_add,Nat.add_right_comm,← tail_affine,last.1,last.2]
    rw [Nat.mul_add,Nat.mul_left_comm (3^22)]

/-- The collision and both survival checks hold for the entire family. -/
theorem collision_lift (t : ℕ) :
    (∀ j ≤ 34, collSeed t + 4 ≤ Nat.repeat (rule false) j (collSeed t + 4)) ∧
    (∀ j ≤ 34, collSeed t ≤ Nat.repeat (rule false) j (collSeed t)) ∧
    Nat.repeat (rule false) 34 (collSeed t) = Nat.repeat (rule false) 34 (collSeed t+4) ∧
    Nat.repeat (rule false) 34 (collSeed t) = 27822043514 + 31381059609*t := by
  have low := coll_branch 15231450875 t (by decide +kernel) (by decide +kernel)
  have high := coll_branch 15231450879 t (by decide +kernel) (by decide +kernel)
  rw [collSeed, Nat.add_right_comm 15231450875 _ 4]
  exact ⟨high.1,low.1,low.2.trans high.2.symm,low.2⟩

/-- Both seeds have 34 low bits followed by the binary expansion of t. -/
theorem coll_width {m t : ℕ} (lo : 2^m ≤ t) (hi : t < 2^(m+1)) :
    width (collSeed t) = 35+m ∧ width (collSeed t+4) = 35+m := by
  have pos := (Nat.two_pow_pos m).trans_le lo
  have top : width t = 1+m := by
    rw [Nat.pow_succ] at hi
    have lt : t-2^m < 2^m := by omega
    have h := width_plus (by decide : 0 < 1) lt
    rwa [Nat.one_mul,Nat.add_sub_of_le lo,(width_one (by decide : 0 < 1)).mpr rfl] at h
  rw [collSeed,Nat.add_comm 15231450875, Nat.mul_comm (2^34), Nat.add_assoc,
    width_plus pos (by decide), width_plus pos (by decide), top]
  omega

end SmallMachineRank.Entropy
