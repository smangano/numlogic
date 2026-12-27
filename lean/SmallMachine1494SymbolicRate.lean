import Std

/-!
# An elementary comparison of polynomial and exponential bounds

Taking k = 2^t makes the polynomial at most a power of two whose
exponent is linear in t. The quadratic lower bound on 2^t then suffices.
-/

namespace SmallMachine1494Symbolic

private theorem square_le_exp (t : Nat) (ht : 4 ≤ t) : t * t ≤ 2^t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : 4 ≤ t
    · have := ih h
      have lower := Nat.mul_le_mul_left t h
      rw [Nat.pow_succ, Nat.succ_mul, Nat.mul_succ]
      omega
    · have : t = 3 := by omega
      subst t
      decide

/-- The comparison holds at arbitrarily large indices. -/
theorem beat_polynomial_from (A B C d lo : Nat) :
    ∃ k : Nat, lo ≤ k ∧ C * (A + B*k + 1)^d < 2^k := by
  let a := A + B + 1
  let t := C + a*d + d + lo + 4
  have ht : 4 ≤ t := by unfold t; omega
  have high : t < 2^t := Nat.lt_two_pow_self
  refine ⟨2^t, Nat.le_trans (show lo ≤ t by unfold t; omega) (Nat.le_of_lt high), ?_⟩
  have linear : A + B * 2^t + 1 ≤ 2^(a + t) := by
    have hA := Nat.mul_le_mul_left A (Nat.one_le_two_pow (n := t))
    rw [Nat.mul_one] at hA
    rw [Nat.pow_add 2 a t]
    apply Nat.le_trans _ (Nat.mul_le_mul_right (2^t)
      (Nat.le_of_lt (Nat.lt_two_pow_self (n := a))))
    unfold a
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  have exponent : C + (a + t) * d < 2^t := by
    have h := Nat.mul_le_mul_left t (show d + 1 ≤ t by unfold t; omega)
    have h' : C + a*d < t := by unfold t; omega
    rw [Nat.mul_succ] at h
    rw [Nat.add_mul]
    exact Nat.lt_of_lt_of_le (by omega) (square_le_exp t ht)
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.le_of_lt (Nat.lt_two_pow_self (n := C))) (Nat.pow_le_pow_left linear d))
  rw [← Nat.pow_mul, ← Nat.pow_add]
  exact Nat.pow_lt_pow_right (by decide) exponent

theorem beat_polynomial (A B C d : Nat) :
    ∃ k : Nat, C * (A + B*k + 1)^d < 2^k := by
  obtain ⟨k, _, h⟩ := beat_polynomial_from A B C d 0
  exact ⟨k, h⟩

end SmallMachine1494Symbolic
