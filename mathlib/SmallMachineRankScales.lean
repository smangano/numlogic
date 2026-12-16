import Mathlib.Data.Nat.Log

/-!
# Choosing the prefix length and the waiting time

Put b = 2^q. Among b−1 consecutive q-bit blocks, forbidding the
all-ones digit in every block cuts the number of choices at least
in half. Take n+12 such groups to pay for 4096 times a wait of 2^n.
Each increment of n costs q*(b−1) bits for the prefix and one more
for the wait. The spare unit in the final exponent absorbs fixed costs.
-/

namespace SmallMachineRank.Low

/-- Integer form of the first two terms in the binomial expansion. -/
private theorem first_two (a n : ℕ) : (a+n)*a^n ≤ a*(a+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : (a+(n+1))*a ≤ (a+n)*(a+1) := by
      rw [← Nat.add_assoc,Nat.succ_mul,Nat.mul_succ]
      omega
    calc
      _ = ((a+(n+1))*a)*a^n := by rw [Nat.pow_succ']; ac_rfl
      _ ≤ (a+n)*(a+1)*a^n := Nat.mul_le_mul_right _ step
      _ = (a+n)*a^n*(a+1) := Nat.mul_right_comm _ _ _
      _ ≤ a*(a+1)^n*(a+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ,Nat.mul_assoc]

private theorem half (b : ℕ) (hb : 1 < b) : 2*(b-1)^(b-1) ≤ b^(b-1) := by
  have top := first_two (b-1) (b-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at top
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b-1 by omega)
  rw [← Nat.mul_assoc,Nat.mul_two]
  exact top

/-- Each full group gives a factor of two, and 4096 = 2^12. -/
private theorem saving (q n : ℕ) (hq : 0 < q) :
    4096 * 2^n * (2^q-1)^((2^q-1)*(n+12)) ≤ 2^(q*((2^q-1)*(n+12))) := by
  have h := Nat.pow_le_pow_left (half (2^q) (Nat.one_lt_two_pow hq.ne')) (n+12)
  rw [Nat.mul_pow,Nat.add_comm n 12,Nat.pow_add 2 12,← Nat.pow_mul,← Nat.pow_mul,
      ← Nat.pow_mul] at h
  rw [Nat.add_comm n 12]
  exact h

/-- A geometric scale that changes by the factor 2^A at each step. -/
private theorem bracket (A C D Q : ℕ) (pos : 0 < A) (large : 2^(A*(D+12)+C) ≤ Q) :
    ∃ n : ℕ, D ≤ n ∧ 2^(A*(n+12)+C) ≤ Q ∧ Q < 2^(A*(n+13)+C) := by
  have bound := Nat.le_log_of_pow_le (by decide : 1 < 2) large
  have start : D+12 ≤ (Nat.log 2 Q - C) / A := by
    rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm]
    omega
  let n := (Nat.log 2 Q - C) / A - 12
  have eq : n+12 = (Nat.log 2 Q - C) / A := by unfold n; omega
  refine ⟨n,by omega, ?_, ?_⟩
  · rw [eq]
    apply Nat.pow_le_of_le_log (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) large))
    have := Nat.mul_div_le (Nat.log 2 Q - C) A
    omega
  · apply Nat.lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) Q)
    apply Nat.pow_le_pow_right (by decide)
    rw [show n+13 = (Nat.log 2 Q - C) / A + 1 by omega]
    have := Nat.lt_mul_div_succ (Nat.log 2 Q - C) pos
    omega

/-- Frequencies can be bounded uniformly at every sufficiently large
scale Q. Only the lower threshold depends on the extra constant C. -/
theorem scales (q C : ℕ) (hq : 0 < q) :
    ∃ N : ℕ, ∀ Q : ℕ, N ≤ Q → ∃ k r : ℕ, 0 < r ∧ 8 * Q ≤ r^(q*(2^q-1)+2) ∧
      2^(q*k) ≤ Q ∧ 4096 * r * (2^q-1)^k ≤ 2^(q*k) ∧ 64 * r * C * 2^(q*k) ≤ Q := by
  let A := q*(2^q-1)+1
  let D := 3 + 13*A + C
  have pos : 0 < A := Nat.succ_pos _
  refine ⟨2^(A*(D+12)+C),?_⟩
  intro Q big
  obtain ⟨n,hn,lower,upper⟩ := bracket A C D Q pos big
  let k := (2^q-1)*(n+12)
  have split : A*(n+12) = q*k + (n+12) := by unfold A k; rw [Nat.succ_mul,Nat.mul_assoc]
  rw [split] at lower
  refine ⟨k,2^n,Nat.two_pow_pos _,?_,?_,saving q n hq,?_⟩
  · change 2^3 * Q ≤ (2^n)^(A+1)
    apply Nat.le_trans (Nat.mul_le_mul_left _ upper.le)
    rw [← Nat.pow_add,← Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.mul_add A n 13,Nat.mul_succ n,Nat.mul_comm n A,Nat.mul_comm A 13]
    unfold D at hn
    omega
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) lower
  · have small : C ≤ 2^C := Nat.le_of_lt Nat.lt_two_pow_self
    change 2^6 * 2^n * C * 2^(q*k) ≤ Q
    apply Nat.le_trans _ lower
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small))
    rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end SmallMachineRank.Low
