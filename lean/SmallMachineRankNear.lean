import CollatzPowerPrefixes

/-!
# Arbitrarily late powers of three just below powers of two

Request a binary prefix of q+1 ones in the integer prefix theorem.
The extra one keeps the requested prefix positive even for q = 0.
-/

namespace SmallMachineRank

theorem near_power (q N : Nat) :
    ∃ s l : Nat, N ≤ s ∧ 3^s < 2^l ∧ (2^l - 3^s) * 2^q ≤ 2^l := by
  let a := 2^(q+1)-1
  have pos : 0 < 2^q := Nat.pow_pos (by decide)
  have scale : 2^(q+1) = 2^q * 2 := Nat.pow_succ _ _
  have eq : a+1 = 2^(q+1) := by dsimp [a]; omega
  obtain ⟨s,u,late,_,bin⟩ :=
    CollatzPowerPrefixes.arbitrary_prefix a N (by omega)
  have bot : a*2^(u+1) ≤ 3^s := by
    rw [← bin]
    exact Nat.div_mul_le_self _ _
  have top : 3^s < (a+1)*2^(u+1) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp
    rw [bin]
    omega
  refine ⟨s,q+1+(u+1),late,?_⟩
  rw [Nat.pow_add,← eq]
  have gap : (a+1)*2^(u+1) - 3^s ≤ 2^(u+1) := by
    rw [Nat.succ_mul, Nat.sub_le_iff_le_add, Nat.add_comm (2^(u+1))]
    exact Nat.add_le_add_right bot _
  refine ⟨top,?_⟩
  rw [Nat.mul_comm _ (2^q)]
  exact Nat.mul_le_mul (by omega) gap

end SmallMachineRank
