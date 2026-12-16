import Std

/-!
# Multiplicative order of 3 on a binary block

Squaring lifts the exact power of two dividing a period difference by one.
The parity argument also used in `SmallMachinePowerOrder` works for every
width, including odd widths.  This standalone version proves both directions.
-/

namespace BooleanMachine

/-- The multiplier for a full period differs from 1 by exactly an odd
multiple of the modulus. -/
private theorem exact_lift (k : Nat) :
    ∃ a : Nat, 3 ^ (2 ^ (k + 1)) = 1 + 2 ^ (k + 3) * a ∧ a % 2 = 1 := by
  induction k with
  | zero => exact ⟨1, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨a, e, odd⟩ := ih
    refine ⟨a + 2 ^ (k + 2) * (a * a), ?_, ?_⟩
    · rw [Nat.pow_succ 2 (k + 1), Nat.pow_mul, e, Nat.pow_two,
        Nat.pow_succ 2 (k + 3), Nat.pow_succ 2 (k + 2)]
      grind
    · rw [Nat.pow_succ', Nat.mul_assoc 2, Nat.add_mul_mod_self_left, odd]

/-- Raising 1 + M*a to the n-th power preserves the parity of n in
the new coefficient, whenever M is even and a is odd. -/
private theorem lift_power {M a : Nat} (hm : M % 2 = 0) (ha : a % 2 = 1) (n : Nat) :
    ∃ z, (1 + M * a)^n = 1 + M * z ∧ z % 2 = n % 2 := by
  induction n with
  | zero => exact ⟨0, by simp, rfl⟩
  | succ n ih =>
    obtain ⟨z, hz, pz⟩ := ih
    refine ⟨z + a + M * (z * a), ?_, ?_⟩
    · rw [Nat.pow_succ, hz]
      grind
    · rw [Nat.add_mod, Nat.mul_mod M, hm, Nat.add_mod z a, pz, ha]
      omega

private theorem even_factor {M a u n : Nat} (hp : 0 < M) (hm : M % 2 = 0)
    (ha : a % 2 = 1) (hu : u % 2 = 1)
    (h : ((1 + M * a)^n * u) % (M * 2) = u % (M * 2)) : 2 ∣ n := by
  obtain ⟨z, hz, pz⟩ := lift_power hm ha n
  rw [hz, Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h
  obtain ⟨i, j, hij⟩ := Nat.mod_eq_mod_iff.mp h
  have e : M * (z * u + i * 2) = M * (j * 2) := by
    rw [Nat.mul_add, Nat.mul_left_comm M i, Nat.mul_left_comm M j]
    omega
  have := Nat.eq_of_mul_eq_mul_left hp e
  have p : (z * u) % 2 = 0 := by omega
  rw [Nat.mul_mod, hu, pz] at p
  apply Nat.dvd_of_mod_eq_zero
  simpa using p

private theorem exponent_dvd (k : Nat) {u n : Nat} (hu : u % 2 = 1)
    (h : 3^n * u % 2^(k+3) = u % 2^(k+3)) : 2^(k+1) ∣ n := by
  induction k with
  | zero =>
    have d : 4 ∣ 2^(0+3) := by decide
    have e : 3^n * u % 4 = u % 4 := by
      rw [← Nat.mod_mod_of_dvd _ d, ← Nat.mod_mod_of_dvd u d, h]
    exact even_factor (M := 2) (a := 1) (by decide) rfl rfl hu e
  | succ k ih =>
    have d := Nat.pow_dvd_pow 2 (show k+3 ≤ k+1+3 by omega)
    obtain ⟨m, hm⟩ := ih (by
      rw [← Nat.mod_mod_of_dvd _ d, ← Nat.mod_mod_of_dvd u d, h])
    obtain ⟨a, e, odd⟩ := exact_lift k
    rw [hm, Nat.pow_mul, e, Nat.pow_succ 2 (k + 3)] at h
    have em : 2^(k+3) % 2 = 0 := by rw [Nat.pow_succ', Nat.mul_mod_right]
    rw [hm, Nat.pow_succ 2 (k + 1)]
    exact Nat.mul_dvd_mul_left _ (even_factor (Nat.pow_pos (by decide)) em odd hu h)

private theorem add_period (k s j : Nat) :
    3^(s + j * 2^(k+1)) % 2^(k+3) = 3^s % 2^(k+3) := by
  obtain ⟨a, e, odd⟩ := exact_lift k
  have em : 2^(k+3) % 2 = 0 := by rw [Nat.pow_succ', Nat.mul_mod_right]
  obtain ⟨z, hz, _⟩ := lift_power em odd j
  rw [Nat.pow_add, Nat.mul_comm j, Nat.pow_mul, e, hz, Nat.mul_add, Nat.mul_one,
    Nat.mul_left_comm (3^s), Nat.add_mul_mod_self_left]

private theorem exponent_mod (k s t : Nat) (le : t ≤ s)
    (eq : 3^s % 2^(k+3) = 3^t % 2^(k+3)) : s % 2^(k+1) = t % 2^(k+1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  have odd : 3^t % 2 = 1 := by rw [Nat.pow_mod]; simp
  rw [Nat.add_comm t n, Nat.pow_add] at eq
  obtain ⟨j, rfl⟩ := exponent_dvd k odd eq
  exact Nat.add_mul_mod_self_left _ _ _

/-- Two powers of three agree on h low bits precisely when their exponents
agree on h−2 low bits, for h ≥ 3. -/
theorem three_period (h : Nat) (hh : 3 ≤ h) (s t : Nat) :
    3^s % 2^h = 3^t % 2^h ↔ s % 2^(h-2) = t % 2^(h-2) := by
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le hh
  rw [show h = k + 3 by omega, show k + 3 - 2 = k + 1 by omega]
  constructor
  · intro eq
    rcases Nat.le_total t s with le | le
    · exact exponent_mod k s t le eq
    · exact (exponent_mod k t s le eq.symm).symm
  · intro eq
    obtain ⟨i, j, he⟩ := Nat.mod_eq_mod_iff.mp eq
    rw [← add_period k s i, he, add_period]

end BooleanMachine
