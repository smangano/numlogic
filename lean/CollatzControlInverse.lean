import CollatzRunDescent

/-!
# Bounded construction of a Collatz preimage

For a positive target prime to three, each backwards step can insert one odd
tick and at most three halvings while keeping the new target prime to three.
After inserting `m` odd ticks we obtain a prefix of length at most `4*m`.
In particular, a target below `3^m` admits a seed fitting in that prefix.
-/

namespace BooleanMachine

open CollatzDescent CollatzRunDescent

/-- Every tick in a block of explicit halvings is even. -/
theorem control_halvings (y e : Nat) : oddCount (2^e * y) e = 0 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [show 2^(e+1) * y = 2 * (2^e * y) by rw [Nat.pow_succ]; ac_rfl]
    simp [oddCount_succ, ih]

/-- Pick the number `e` of even ticks after the odd one. Multiplication
by `2^(e+1)` must send `y` to 4 or 7 modulo nine. -/
private theorem predecessor (y : Nat) (hy : 0 < y) (hu : y % 3 ≠ 0) :
    ∃ e x, e ≤ 3 ∧ 0 < x ∧ x % 3 ≠ 0 ∧ x % 2 ≠ 0 ∧
      3*x + 1 = 2^(e+1) * y := by
  by_cases h1 : y % 9 = 2 ∨ y % 9 = 8
  · refine ⟨0, (2*y-1)/3, ?_⟩
    simp only [Nat.zero_add, Nat.pow_one]
    omega
  by_cases h2 : y % 9 = 1 ∨ y % 9 = 4
  · refine ⟨1, (4*y-1)/3, ?_⟩
    rw [show (2 : Nat)^(1+1) = 4 by rfl]
    omega
  by_cases h3 : y % 9 = 5
  · refine ⟨2, (8*y-1)/3, ?_⟩
    rw [show (2 : Nat)^(2+1) = 8 by rfl]
    omega
  · refine ⟨3, (16*y-1)/3, ?_⟩
    rw [show (2 : Nat)^(3+1) = 16 by rfl]
    have h9 : y % 9 % 3 ≠ 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
      exact hu
    have h7 : y % 9 = 7 := by omega
    omega

/-- A positive target prime to three has a preimage with exactly `m`
odd ticks and a total cost of at most four ticks per odd tick. -/
theorem control_inverse (m y : Nat) (hy : 0 < y) (hu : y % 3 ≠ 0) :
    ∃ k p, k ≤ 4*m ∧ p * 3^m ≤ 2^k * y ∧ oddCount p k = m ∧ iterate p k = y := by
  induction m generalizing y with
  | zero => exact ⟨0, y, by simp⟩
  | succ m ih =>
    obtain ⟨e, x, he, hx, unit, odd, eq⟩ := predecessor y hy hu
    have stepX : step x = 2^e * y := by
      rw [step, if_neg odd, eq, show 2^(e+1) * y = 2 * (2^e * y) by
        rw [Nat.pow_succ]; ac_rfl]
      simp
    obtain ⟨k, p, hk, bound, count, target⟩ := ih x hx unit
    refine ⟨k + (e+1), p, by omega, ?_, ?_, ?_⟩
    · calc
        p * 3^(m+1) = (p * 3^m) * 3 := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ (2^k * x) * 3 := Nat.mul_le_mul_right _ bound
        _ = 2^k * (3*x) := by ac_rfl
        _ ≤ 2^k * (2^(e+1) * y) := Nat.mul_le_mul_left _ (by omega)
        _ = 2^(k + (e+1)) * y := by rw [Nat.pow_add 2 k (e+1), Nat.mul_assoc]
    · rw [oddCount_add_steps, count, target, oddCount_succ, if_neg odd,
        stepX, control_halvings]
    · rw [iterate_add_steps, target, iterate_succ, stepX, iterate_two_pow_mul]

end BooleanMachine
