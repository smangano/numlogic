import CollatzRunDescent

/-!
# Entry formulas for the three-clock negative shadow

The negative integer `-10` follows the accelerated parity block `EOO` and
returns to itself.  Positive residues `2^(3*k)-10` shadow that block for
`k` repetitions.  Affine lifting then gives the two exact entry formulas
used for Mersenne shadow-exit comparisons.
-/

namespace CollatzMersenneShadowExitEntry

open CollatzDescent CollatzRunDescent

/-- One symbolic `EOO` block.  The positivity assumption avoids truncated
subtraction in `Nat`. -/
private theorem shadow_block_three (p : Nat) (hp : 2 ≤ p) :
    iterate (8 * p - 10) 3 = 9 * p - 10 ∧
      oddCount (8 * p - 10) 3 = 2 := by
  have hzero : 8 * p - 10 = 2 * (4 * p - 5) := by omega
  have hone : 4 * p - 5 = 1 + 2 * (2 * p - 3) := by omega
  have hstepOne : step (4 * p - 5) = 6 * p - 7 := by
    rw [hone, step_one_add_two_mul]
    omega
  have htwo : 6 * p - 7 = 1 + 2 * (3 * p - 4) := by omega
  have hstepTwo : step (6 * p - 7) = 9 * p - 10 := by
    rw [htwo, step_one_add_two_mul]
    omega
  have heven : (8 * p - 10) % 2 = 0 := by rw [hzero]; simp
  have hoddOne : (4 * p - 5) % 2 ≠ 0 := by rw [hone]; simp
  have hoddTwo : (6 * p - 7) % 2 ≠ 0 := by rw [htwo]; simp
  constructor
  · change step (step (step (8 * p - 10))) = 9 * p - 10
    rw [hzero, step_two_mul, hstepOne, hstepTwo]
  · rw [oddCount_succ, if_pos heven, hzero, step_two_mul,
      oddCount_succ, if_neg hoddOne, hstepOne, oddCount_succ,
      if_neg hoddTwo]
    rfl

/-- Core shadow exit: `2^(3*k)-10` follows `k` copies of `EOO`. -/
private theorem shadow_exit_core (j : Nat) :
    let k := j + 2
    iterate (2 ^ (3 * k) - 10) (3 * k) = 3 ^ (2 * k) - 10 ∧
      oddCount (2 ^ (3 * k) - 10) (3 * k) = 2 * k := by
  induction j with
  | zero => decide
  | succ j ih =>
      let k := j + 2
      have hk : 2 ≤ k := by dsimp [k]; omega
      have hpowThree : 2 ≤ 3 ^ (2 * k) := by
        exact Nat.le_trans (by decide : 2 ≤ 3 ^ 1)
          (Nat.pow_le_pow_right (by decide) (by omega))
      have ihk :
          iterate (2 ^ (3 * k) - 10) (3 * k) = 3 ^ (2 * k) - 10 ∧
            oddCount (2 ^ (3 * k) - 10) (3 * k) = 2 * k := by
        simpa [k] using ih
      change
        iterate (2 ^ (3 * (k + 1)) - 10) (3 * (k + 1)) =
            3 ^ (2 * (k + 1)) - 10 ∧
          oddCount (2 ^ (3 * (k + 1)) - 10) (3 * (k + 1)) =
            2 * (k + 1)
      have hexpTwo : 3 * (k + 1) = 3 * k + 3 := by omega
      have hexpThree : 2 * (k + 1) = 2 * k + 2 := by omega
      have hinput :
          2 ^ (3 * (k + 1)) - 10 =
            (2 ^ (3 * k) - 10) + 2 ^ (3 * k) * 7 := by
        rw [hexpTwo, Nat.pow_add]
        simp only [Nat.reducePow]
        have hpos : 10 ≤ 2 ^ (3 * k) := by
          have hkle : 6 ≤ 3 * k := by omega
          exact Nat.le_trans (by decide : 10 ≤ 2 ^ 6)
            (Nat.pow_le_pow_right (by decide) hkle)
        omega
      have firstValue :
          iterate (2 ^ (3 * (k + 1)) - 10) (3 * k) =
            8 * 3 ^ (2 * k) - 10 := by
        rw [hinput, iterate_add_pow_mul, ihk.1, ihk.2]
        have hp : 10 ≤ 3 ^ (2 * k) := by
          have hkle : 4 ≤ 2 * k := by omega
          exact Nat.le_trans (by decide : 10 ≤ 3 ^ 4)
            (Nat.pow_le_pow_right (by decide) hkle)
        omega
      have firstCount :
          oddCount (2 ^ (3 * (k + 1)) - 10) (3 * k) = 2 * k := by
        rw [hinput, oddCount_add_pow_mul, ihk.2]
      obtain ⟨blockValue, blockCount⟩ := shadow_block_three (3 ^ (2 * k)) hpowThree
      constructor
      · rw [hexpTwo, iterate_add_steps, ← hexpTwo, firstValue, blockValue, hexpThree,
          Nat.pow_add]
        simp only [Nat.reducePow]
        rw [Nat.mul_comm 9]
      · rw [hexpTwo, oddCount_add_steps, ← hexpTwo, firstCount, firstValue, blockCount,
          hexpThree]

/-- Public condition-form of the exact `-10` shadow exit. -/
theorem shadow_exit (k : Nat) (hk : 2 ≤ k) :
    iterate (2 ^ (3 * k) - 10) (3 * k) = 3 ^ (2 * k) - 10 ∧
      oddCount (2 ^ (3 * k) - 10) (3 * k) = 2 * k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa [Nat.add_comm] using shadow_exit_core j

/-- The left entry is simply the first `3*k` clocks of its all-odd run. -/
theorem left_entry (k b u : Nat) (hu : 0 < u) :
    iterate (2 ^ (3 * k + b) * u - 1) (3 * k) =
        3 ^ (3 * k) * 2 ^ b * u - 1 ∧
      oddCount (2 ^ (3 * k + b) * u - 1) (3 * k) = 3 * k := by
  have hq : 0 < 2 ^ b * u :=
    Nat.mul_pos (Nat.pow_pos (by decide)) hu
  have hinput :
      2 ^ (3 * k + b) * u - 1 = 2 ^ (3 * k) * (2 ^ b * u) - 1 := by
    rw [Nat.pow_add]
    ac_rfl
  rw [hinput, iterate_two_pow_mul_sub_one (2 ^ b * u) (3 * k) hq,
    oddCount_two_pow_mul_sub_one (2 ^ b * u) (3 * k) hq]
  constructor
  · congr 1
    ac_rfl
  · rfl

/-- Continuing the remaining `b` all-odd clocks gives the full exact left
run, including its affine coefficient. -/
theorem left_entry_after_b (k b u : Nat) (hu : 0 < u) :
    iterate (2 ^ (3 * k + b) * u - 1) (3 * k + b) =
        3 ^ (3 * k + b) * u - 1 ∧
      oddCount (2 ^ (3 * k + b) * u - 1) (3 * k + b) = 3 * k + b := by
  exact ⟨iterate_two_pow_mul_sub_one u (3 * k + b) hu,
    oddCount_two_pow_mul_sub_one u (3 * k + b) hu⟩

/-- The shifted entry `9*z-1` shadows `-10` for `3*k` clocks. -/
theorem right_entry (k b u : Nat) (hk : 2 ≤ k) (hu : 0 < u) :
    let z := 2 ^ (3 * k + b) * u - 1
    iterate (9 * z - 1) (3 * k) = 3 ^ (2 * k + 2) * 2 ^ b * u - 10 ∧
      oddCount (9 * z - 1) (3 * k) = 2 * k := by
  dsimp only
  obtain ⟨baseValue, baseCount⟩ := shadow_exit k hk
  let P := 3 ^ (2 * k)
  let Q := 9 * (2 ^ b * u)
  have hpow : 10 ≤ 2 ^ (3 * k) := by
    have hkle : 6 ≤ 3 * k := by omega
    exact Nat.le_trans (by decide : 10 ≤ 2 ^ 6)
      (Nat.pow_le_pow_right (by decide) hkle)
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    have hbu : 0 < 2 ^ b * u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
    omega
  have hstart :
      9 * (2 ^ (3 * k + b) * u - 1) - 1 =
        (2 ^ (3 * k) - 10) + 2 ^ (3 * k) * (Q - 1) := by
    have hfactor : 2 ^ (3 * k + b) * u = 2 ^ (3 * k) * (2 ^ b * u) := by
      rw [Nat.pow_add]
      ac_rfl
    rw [hfactor]
    dsimp [Q]
    have hbu : 0 < 2 ^ b * u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
    have hxy : 0 < 2 ^ (3 * k) * (2 ^ b * u) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) hbu
    have hleft :
        9 * (2 ^ (3 * k) * (2 ^ b * u) - 1) - 1 =
          9 * (2 ^ (3 * k) * (2 ^ b * u)) - 10 := by omega
    have hsplit :
        9 * (2 ^ b * u) = 1 + (9 * (2 ^ b * u) - 1) := by omega
    have hprod :
        2 ^ (3 * k) * (9 * (2 ^ b * u)) =
          2 ^ (3 * k) + 2 ^ (3 * k) * (9 * (2 ^ b * u) - 1) := by
      rw [hsplit, Nat.mul_add]
      simp
    rw [hleft]
    have hreorder :
        9 * (2 ^ (3 * k) * (2 ^ b * u)) =
          2 ^ (3 * k) * (9 * (2 ^ b * u)) := by ac_rfl
    rw [hreorder, hprod]
    omega
  have hproduct : P * Q = P + P * (Q - 1) := by
    have hsplit : Q = 1 + (Q - 1) := by omega
    rw [hsplit, Nat.mul_add]
    simp
  have hP : 10 ≤ P := by
    dsimp [P]
    have hkle : 4 ≤ 2 * k := by omega
    exact Nat.le_trans (by decide : 10 ≤ 3 ^ 4)
      (Nat.pow_le_pow_right (by decide) hkle)
  constructor
  · rw [hstart, iterate_add_pow_mul, baseValue, baseCount]
    have hvalue :
        (P - 10) + P * (Q - 1) = P * Q - 10 := by omega
    rw [show 3 ^ (2 * k) = P by rfl, hvalue]
    dsimp [P, Q]
    have hthree : 3 ^ (2 * k + 2) = 9 * 3 ^ (2 * k) := by
      rw [Nat.pow_add]
      simp
      ac_rfl
    rw [hthree]
    ac_rfl
  · rw [hstart, oddCount_add_pow_mul, baseCount]

end CollatzMersenneShadowExitEntry
