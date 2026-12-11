import CollatzRunDescent
import CollatzMersenneHardLift

/-!
# Actual post-crest states for exponents congruent to five modulo eight

After three shortcuts the state has two prescribed low bits. Increasing
the parameter by a power of two flips the corresponding higher bit
without changing the lower ones.
-/

namespace CollatzTiltedFamily

open CollatzDescent CollatzRunDescent

/-- The state three shortcuts after the crest for this exponent class. -/
def X (r : Nat) := (3 ^ (r + 1) - 1) / 8

/-- The same state parametrized by the exponent `r = 8*k + 5`. -/
def seed (k : Nat) := (3 ^ (8 * k + 6) - 1) / 8

theorem seed_eq_X (k : Nat) : seed k = X (8 * k + 5) := rfl

private theorem power_mod_thirty_two (r : Nat) (hr : r % 8 = 5) :
    3 ^ r % 32 = 19 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = 8 * k + 5 := ⟨r / 8, by omega⟩
  rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (3 ^ 8),
    show (3 : Nat) ^ 8 % 32 = 1 by decide, Nat.one_pow]

/-- The first three post-crest inputs are even, odd, even. The next
state is exactly `X r` and begins with at least two odd inputs. -/
theorem crest_three (r : Nat) (hr : r % 8 = 5) :
    iterate (3 ^ r - 1) 1 = (3 ^ r - 1) / 2 ∧
    iterate (3 ^ r - 1) 2 = (3 ^ (r + 1) - 1) / 4 ∧
    iterate (3 ^ r - 1) 3 = X r ∧
    oddCount (3 ^ r - 1) 3 = 1 ∧ X r % 4 = 3 := by
  have power := power_mod_thirty_two r hr
  have pos : 0 < 3 ^ r := Nat.pow_pos (by decide)
  have even : (3 ^ r - 1) % 2 = 0 := by omega
  have odd : (3 ^ r - 1) / 2 % 2 ≠ 0 := by omega
  have next : (3 ^ (r + 1) - 1) / 4 % 2 = 0 := by rw [Nat.pow_succ]; omega
  have first : step (3 ^ r - 1) = (3 ^ r - 1) / 2 := by
    rw [step, if_pos even]
  have second : step ((3 ^ r - 1) / 2) = (3 ^ (r + 1) - 1) / 4 := by
    rw [step, if_neg odd, Nat.pow_succ]
    omega
  have third : step ((3 ^ (r + 1) - 1) / 4) = X r := by
    rw [step, if_pos next, X]
    omega
  refine ⟨first, ?_, ?_, ?_, ?_⟩
  · change step (step (3 ^ r - 1)) = _
    rw [first, second]
  · change step (step (step (3 ^ r - 1))) = _
    rw [first, second, third]
  · simp [oddCount, first, second, even, odd, next]
  · rw [X, Nat.pow_succ]
    omega

theorem seed_mod_four (k : Nat) : seed k % 4 = 3 := by
  rw [seed_eq_X]
  exact (crest_three (8 * k + 5) (by omega)).2.2.2.2

/-- A parameter increment of `2^t` flips bit `t+2` of the state. -/
theorem seed_lift (k t : Nat) :
    ∃ q, seed (k + 2 ^ t) = seed k + 2 ^ (t + 2) * (2 * q + 1) := by
  obtain ⟨a, odd, period⟩ := CollatzMersenneHardLift.exact_power_period (t + 2)
  let n := 8 * k + 6
  have pos : 0 < 3 ^ n := Nat.pow_pos (by decide)
  have hodd : 3 ^ n * a % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod, show 3 % 2 = 1 by decide, Nat.one_pow, odd]
  let q := 3 ^ n * a / 2
  have factor : 3 ^ n * a = 2 * q + 1 := by dsimp [q]; omega
  have shift : 8 * (k + 2 ^ t) + 6 = n + 2 ^ (t + 2 + 1) := by
    dsimp [n]
    rw [Nat.mul_add, show t + 2 + 1 = t + 3 by omega, Nat.pow_add,
      show (2 : Nat) ^ 3 = 8 by decide]
    omega
  have grow : 3 ^ (8 * (k + 2 ^ t) + 6) =
      3 ^ n + 8 * (2 ^ (t + 2) * (2 * q + 1)) := by
    rw [shift, Nat.pow_add, period, Nat.mul_add, Nat.mul_one, ← factor,
      Nat.pow_add 2 (t + 2) 3, show (2 : Nat) ^ 3 = 8 by decide]
    ac_rfl
  refine ⟨q, ?_⟩
  unfold seed
  rw [grow]
  change (3 ^ n + 8 * (2 ^ (t + 2) * (2 * q + 1)) - 1) / 8 =
    (3 ^ n - 1) / 8 + 2 ^ (t + 2) * (2 * q + 1)
  omega

/-- Three successive flips have the same effect on this bit and preserve
the parameter modulo three. -/
theorem seed_three_lift (k t : Nat) :
    ∃ q, seed (k + 3 * 2 ^ t) = seed k + 2 ^ (t + 2) * (2 * q + 1) := by
  obtain ⟨a, ha⟩ := seed_lift k t
  obtain ⟨b, hb⟩ := seed_lift (k + 2 ^ t) t
  obtain ⟨c, hc⟩ := seed_lift (k + 2 ^ t + 2 ^ t) t
  refine ⟨a + b + c + 1, ?_⟩
  rw [show k + 3 * 2 ^ t = k + 2 ^ t + 2 ^ t + 2 ^ t by omega, hc, hb, ha,
    show 2 * (a + b + c + 1) + 1 = (2 * a + 1) + (2 * b + 1) + (2 * c + 1)
      by omega, Nat.mul_add (2 ^ (t + 2)) ((2 * a + 1) + (2 * b + 1)),
    Nat.mul_add (2 ^ (t + 2)) (2 * a + 1) (2 * b + 1)]
  omega

private theorem choose_digit (k t q b : Nat) (small : b < 2)
    (factor : seed k + 1 = 2 ^ (t + 2) * q) :
    ∃ j a, k ≤ j ∧ j % 3 = k % 3 ∧ seed j + 1 = 2 ^ (t + 2) * a ∧ a % 2 = b := by
  by_cases found : q % 2 = b
  · exact ⟨k, q, Nat.le_refl _, rfl, factor, found⟩
  obtain ⟨c, lift⟩ := seed_three_lift k t
  refine ⟨k + 3 * 2 ^ t, q + (2 * c + 1), by omega, by omega, ?_, by omega⟩
  rw [lift, Nat.mul_add (2 ^ (t + 2)) q]
  omega

private theorem divisible_seed (t lower : Nat) :
    ∃ k q, lower ≤ k ∧ k % 3 = 1 ∧ seed k + 1 = 2 ^ (t + 2) * q := by
  induction t with
  | zero =>
    let k := 3 * lower + 1
    have bits := seed_mod_four k
    refine ⟨k, (seed k + 1) / 4, by dsimp [k]; omega, by dsimp [k]; omega, ?_⟩
    change seed k + 1 = 4 * ((seed k + 1) / 4)
    omega
  | succ t ih =>
    obtain ⟨k, q, large, residue, factor⟩ := ih
    obtain ⟨j, a, le, modEq, eq, even⟩ := choose_digit k t q 0 (by decide) factor
    refine ⟨j, a / 2, Nat.le_trans large le, modEq.trans residue, ?_⟩
    rw [eq, show t + 1 + 2 = t + 2 + 1 by omega, Nat.pow_succ 2 (t + 2), Nat.mul_assoc,
      show 2 * (a / 2) = a by omega]

/-- For any prescribed run length at least two, arbitrarily large actual
exponents in the narrower class `13 mod 24` have exactly this many odd
inputs from the third post-crest state, followed by an even input. -/
theorem exact_odd_run (k lower : Nat) :
    ∃ r, lower ≤ r ∧ r % 24 = 13 ∧
      oddCount (X r) (k + 2) = k + 2 ∧ iterate (X r) (k + 2) % 2 = 0 := by
  obtain ⟨i, q, large, residue, factor⟩ := divisible_seed k lower
  obtain ⟨j, a, le, modEq, eq, odd⟩ := choose_digit i k q 1 (by decide) factor
  have positive : 0 < a := by omega
  have start : X (8 * j + 5) = 2 ^ (k + 2) * a - 1 := by
    rw [← seed_eq_X, ← eq, Nat.add_sub_cancel]
  refine ⟨8 * j + 5, by omega, by omega, ?_, ?_⟩
  · rw [start, oddCount_two_pow_mul_sub_one _ _ positive]
  · rw [start, iterate_two_pow_mul_sub_one _ _ positive]
    have parity : 3 ^ (k + 2) * a % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, show 3 % 2 = 1 by decide, Nat.one_pow, odd]
    omega

end CollatzTiltedFamily
