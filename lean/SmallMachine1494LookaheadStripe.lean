import SmallMachine1494LookaheadBits

/-!
# Correctness of the alternating masks used by the boundary game

One period has h bits set and h bits clear. Including out-of-range
indices in the induction lets us check the disjointness of the two
copies in each doubling.
-/

namespace SmallMachine1494Symbolic.Delay.Packed

private theorem stripe_spec (d h i a : Nat) (ha : a < 2*h) :
    (stripe d h).testBit ((2*h)*i+a) = decide (i < 2^d ∧ a < h) := by
  induction d generalizing i with
  | zero =>
    rw [stripe, Nat.testBit_two_pow_sub_one, Nat.pow_zero]
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.mul_succ]
      simp [show ¬ (2*h*i + 2*h + a < h) by omega]
  | succ d ih =>
    rw [stripe, Nat.testBit_or, Nat.testBit_shiftLeft, ih, Nat.pow_succ,
      Nat.mul_comm (2^d) (2*h)]
    by_cases hi : i < 2^d
    · have le := Nat.mul_le_mul_left (2*h) hi
      rw [Nat.mul_succ] at le
      have off : ¬ (2*h*i+a ≥ 2*h*2^d) := by omega
      simp [off,hi,show i < 2^d*2 by omega]
    · have le := Nat.mul_le_mul_left (2*h) (Nat.le_of_not_lt hi)
      have on : 2*h*i+a ≥ 2*h*2^d := by omega
      have pos : 2*h*i+a - 2*h*2^d = 2*h*(i-2^d)+a := by rw [Nat.mul_sub]; omega
      rw [pos, ih]
      simp [on,hi,show i-2^d < 2^d ↔ i < 2^d*2 by omega]

theorem merge_low (d h x y : Nat) {i a : Nat} (hi : i < 2^d) (ha : a < h) :
    (merge d h x y).testBit ((2*h)*i+a) = x.testBit ((2*h)*i+a) := by
  rw [merge, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and,
    stripe_spec d h i a (by omega), Nat.testBit_shiftLeft]
  cases i with
  | zero => simp [ha, Nat.not_le_of_lt ha, hi]
  | succ i =>
    have pos : 2*h*(i+1)+a-h = 2*h*i+(a+h) := by rw [Nat.mul_succ]; omega
    rw [pos, stripe_spec d h i (a+h) (by omega)]
    simp [ha,hi,show ¬ a+h < h by omega]

theorem merge_high (d h x y : Nat) {i a : Nat} (hi : i < 2^d) (ha : a < h) :
    (merge d h x y).testBit ((2*h)*i+a+h) = y.testBit ((2*h)*i+a+h) := by
  rw [merge, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftLeft,
      Nat.add_sub_cancel, stripe_spec d h i a (by omega)]
  have off : (stripe d h).testBit (2*h*i+a+h) = false := by
    rw [Nat.add_assoc, stripe_spec d h i (a+h) (by omega)]
    simp
  simp [off,hi,ha]

end SmallMachine1494Symbolic.Delay.Packed
