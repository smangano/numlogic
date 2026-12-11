import CollatzTiltedCarry

/-!
# Time and width at a 7/13 record

At clock 4r the homogeneous numerator has at most 41r/13 powers of
three. Each further step raises the allowed power more slowly than
the denominator grows. A one-percent margin absorbs the ordinary carry
and the unit difference between the Mersenne start and 2^r.
-/

namespace CollatzTiltedWidth

open CollatzDescent CollatzCoefficient

set_option exponentiation.threshold 1024 in
private theorem margin (r t s : Nat) (large : 13 ≤ r) (count : 13*s ≤ 7*t) :
    100 * 3^(r+s) ≤ 99 * 2^(5*r + (t-4*r)) := by
  let d := r-13
  let a := t-4*r
  have limit : (r+s)*13 ≤ 41*13 + 41*d + 7*a := by dsimp [a, d]; omega
  have width : 65*13 + 65*d + 13*a = (5*r+a)*13 := by dsimp [d]; omega
  have base : (100:Nat)^13 * 3^(41*13) ≤ 99^13 * 2^(65*13) := by
    have h := Nat.pow_le_pow_left (by decide : (100:Nat)*3^41 ≤ 99*2^65) 13
    rwa [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h
  have before : (3:Nat)^(41*d) ≤ 2^(65*d) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) d
  have after : (3:Nat)^(7*a) ≤ 2^(13*a) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) a
  apply (Nat.pow_le_pow_iff_left (by decide : 13 ≠ 0)).mp
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
  calc
    _ ≤ 100^13 * 3^(41*13 + 41*d + 7*a) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) limit)
    _ = 100^13 * 3^(41*13) * 3^(41*d) * 3^(7*a) := by
      rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
    _ ≤ 99^13 * 2^(65*13) * 2^(65*d) * 2^(13*a) :=
      Nat.mul_le_mul (Nat.mul_le_mul base before) after
    _ = _ := by
      rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, ← Nat.add_assoc,
        width]

/-- A record with the stated count and carry bounds cannot survive until
clock 4r. Its remaining value fits strictly below 2^(5r-t). -/
theorem tilted_width (r t : Nat) (large : 13 ≤ r)
    (count : 13 * oddCount (3^r-1) t ≤ 7*t)
    (small : 4 * carry (3^r-1) t < 5 * 2^t)
    (high : 2^r-1 ≤ iterate (3^r-1) t) :
    t < 4*r ∧ iterate (3^r-1) t < 2^(5*r-t) := by
  let w := 5*r + (t-4*r)
  let n := 3^r-1
  have spare : 225 * 2^t ≤ 2^w := by
    have size : 8+t ≤ w := by dsimp [w]; omega
    exact Nat.le_trans (Nat.mul_le_mul_right (2^t) (by decide : 225 ≤ 2^8))
      (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) size)
  have main : 100 * 3^(r + oddCount n t) ≤ 99 * 2^w := margin r t _ large count
  have scaled : 2^t * iterate n t ≤ 3^(r + oddCount n t) + carry n t := by
    rw [iterate_with_carry, Nat.pow_add, Nat.mul_comm (3^r)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _
  have below : 2^t * (iterate n t + 1) < 2^w := by
    rw [Nat.mul_add, Nat.mul_one]
    change 4 * carry n t < 5 * 2^t at small
    omega
  have early : t < 4*r := by
    apply Nat.lt_of_not_ge
    intro late
    have split : w = t+r := by dsimp [w]; omega
    rw [split, Nat.pow_add] at below
    have := Nat.lt_of_mul_lt_mul_left below
    change 2^r-1 ≤ iterate n t at high
    omega
  have split : w = t+(5*r-t) := by dsimp [w]; omega
  rw [split, Nat.pow_add] at below
  exact ⟨early, Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_of_mul_lt_mul_left below)⟩

end CollatzTiltedWidth
