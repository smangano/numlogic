import CollatzTiltedFamily

/-!
# Separation of two parameter prefixes by two continuations

The shifted seed is an exponential function. Its mixed difference factors
into the product of the changes at the two parameter scales. Keeping track
of the exact power of two in each factor separates the two diagonals.
-/

namespace CollatzAdaptiveSeparation

open CollatzTiltedFamily

private theorem split_twos (t d : Nat) (pos : 0 < d) (lt : d < 2 ^ t) :
    ∃ h a, h < t ∧ a % 2 = 1 ∧ d = 2 ^ h * a := by
  induction t generalizing d with
  | zero => simp at lt; omega
  | succ t ih =>
    by_cases odd : d % 2 = 1
    · exact ⟨0, d, by omega, odd, by simp⟩
    rw [Nat.pow_succ] at lt
    obtain ⟨h, a, small, ha, eq⟩ := ih (d / 2) (by omega) (by omega)
    refine ⟨h + 1, a, by omega, ha, ?_⟩
    rw [Nat.pow_succ, Nat.mul_right_comm, ← eq]
    omega

/-- An odd multiple of the parameter period has the same exact valuation. -/
private theorem power_shift (h d : Nat) (odd : d % 2 = 1) :
    ∃ a, a % 2 = 1 ∧ 3 ^ (8 * (2 ^ h * d)) = 1 + 2 ^ (h + 5) * a := by
  obtain ⟨b, hb, period⟩ := CollatzMersenneHardLift.exact_power_period (h + 2)
  let z := 3 ^ (2 ^ (h + 2 + 1))
  have base : z = 1 + 2 ^ (h + 5) * b := period
  have unit : z % 2 = 1 := by
    unfold z
    rw [Nat.pow_mod, show 3 % 2 = 1 by decide, Nat.one_pow]
  have geom (n : Nat) : ∃ c, c % 2 = n % 2 ∧ z ^ n = 1 + 2 ^ (h + 5) * c := by
    induction n with
    | zero => exact ⟨0, rfl, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc, eq⟩ := ih
      refine ⟨b + c * z, ?_, ?_⟩
      · rw [Nat.add_mod, Nat.mul_mod, unit, hb, Nat.mul_one, Nat.mod_mod, hc]
        omega
      · rw [Nat.pow_succ, eq, Nat.add_mul, Nat.one_mul, Nat.mul_add,
          ← Nat.mul_assoc, ← Nat.add_assoc, ← base]
  obtain ⟨a, parity, eq⟩ := geom d
  refine ⟨a, parity.trans odd, ?_⟩
  rw [← Nat.mul_assoc, show 8 * 2 ^ h = 2 ^ (h + 2 + 1) by
    rw [show h + 2 + 1 = 3 + h by omega, Nat.pow_add], Nat.pow_mul]
  exact eq

private theorem seed_power (k : Nat) : 8 * seed k + 1 = 3 ^ (8 * k + 6) := by
  have unit : 3 ^ (8 * k + 6) % 8 = 1 := by
    rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (3 ^ 8),
      show (3 : Nat) ^ 8 % 8 = 1 by decide, Nat.one_pow]
  have pos : 0 < 3 ^ (8 * k + 6) := Nat.pow_pos (by decide)
  unfold seed
  omega

private theorem seed_translate (k d : Nat) :
    8 * seed (k + d) + 1 = (8 * seed k + 1) * 3 ^ (8 * d) := by
  rw [seed_power, seed_power,
      show 8 * (k + d) + 6 = 8 * k + 6 + 8 * d by omega, Nat.pow_add]

private theorem mixed_factor (x d e h t a b : Nat)
    (hd : 3 ^ (8 * d) = 1 + 2 ^ (h + 5) * a)
    (he : 3 ^ (8 * e) = 1 + 2 ^ (t + 5) * b) :
    seed x + seed (x + d + e) =
      seed (x + e) + seed (x + d) +
      2 ^ (t + 2 + (h + 5)) * ((8 * seed x + 1) * a * b) := by
  have cross : (8 * seed x + 1) + (8 * seed (x + d + e) + 1) =
      (8 * seed (x + e) + 1) + (8 * seed (x + d) + 1) +
      8 * (2 ^ (t + 2 + (h + 5)) * ((8 * seed x + 1) * a * b)) := by
    rw [seed_translate (x + d) e, seed_translate x d, seed_translate x e, hd, he,
      Nat.pow_add 2 (t + 2) (h + 5),
      show 2 ^ (t + 5) = 8 * 2 ^ (t + 2) by
        rw [show t + 5 = 3 + (t + 2) by omega, Nat.pow_add]]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    ac_rfl
  omega

private theorem separated (x n m a : Nat) (lt : n < m) (odd : a % 2 = 1) :
    (x + 2 ^ n * a) % 2 ^ m ≠ x % 2 ^ m := by
  intro eq
  obtain ⟨i, j, eq⟩ := Nat.mod_eq_mod_iff.mp eq
  have sum : 2 ^ n * a + i * 2 ^ m = j * 2 ^ m := by omega
  have div : 2 ^ m ∣ 2 ^ n * a := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_left (2 ^ m) i)).mpr
    rw [sum]
    exact Nat.dvd_mul_left _ _
  have twice := Nat.dvd_trans (Nat.pow_dvd_pow 2 lt) div
  rw [Nat.pow_succ] at twice
  have even := (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos n)).mp twice
  have := Nat.mod_eq_zero_of_dvd even
  omega

/-- Two distinct t-bit prefixes and two continuations of opposite parity
give distinct diagonal sums modulo the indicated power of two. -/
theorem mixed_distinct (t k l q p : Nat) (kl : k < l) (lt : l < 2 ^ t)
    (qp : q < p) (opposite : q % 2 ≠ p % 2) :
    (seed (k + 2 ^ t * q) + seed (l + 2 ^ t * p)) % 2 ^ (t + 2 + (t + 5)) ≠
    (seed (k + 2 ^ t * p) + seed (l + 2 ^ t * q)) % 2 ^ (t + 2 + (t + 5)) := by
  obtain ⟨h, c, small, unit, hd⟩ := split_twos t (l - k) (by omega) (by omega)
  obtain ⟨a, ha, da⟩ := power_shift h c unit
  rw [← hd] at da
  obtain ⟨b, hb, eb⟩ := power_shift t (p - q) (by omega)
  let x := k + 2 ^ t * q
  let e := 2 ^ t * (p - q)
  have shift : 2 ^ t * p = 2 ^ t * q + e := by
    unfold e
    rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt qp)]
  have eq := mixed_factor x (l - k) e h t a b da eb
  rw [show l + 2 ^ t * p = x + (l - k) + e by dsimp [x]; omega,
      show k + 2 ^ t * p = x + e by dsimp [x]; omega,
      show l + 2 ^ t * q = x + (l - k) by dsimp [x]; omega]
  change (seed x + _) % _ ≠ _
  rw [eq]
  apply separated _ _ _ _ (by omega)
  rw [Nat.mul_mod, Nat.mul_mod (8 * seed x + 1), ha, hb,
    show (8 * seed x + 1) % 2 = 1 by omega]

end CollatzAdaptiveSeparation
