import SmallMachineRankBand

/-!
# Quantitative consequences of Corollary 9

These statements use only integer arithmetic. The square-root estimate is
written as a squared excess. The waiting-time estimate uses floor binary
logarithms, with an explicit constant independent of the cutoff.
-/

namespace SmallMachineRank
open SmallMachineRegular SmallMachineU Cut

variable {q : Nat} {R : Rel}

/-- An order passing a whole band of finite tests must pay for it in
states or waiting time. Well-foundedness and transitivity are global. -/
theorem finite_test_cost (reg : Presented q R) (tr : Trans R)
    (wf : WellFounded (Edge R)) {B r K L : Nat} (pos : 0 < B) (start : width B < K)
    (passes : ∀ x, K ≤ width x → width x < K + L →
      (∀ i, i ≤ r → B < atTime x i) →
      ∃ d, 0 < d ∧ d ≤ r ∧ R x (atTime x d)) :
    L < r + (6*q)^r := by
  obtain ⟨x,h,bad⟩ := six_state_bound (r:=r) reg tr wf pos start
  have first : B < x ∧ K ≤ width x ∧ width x ≤ K+r+(6*q)^r-1 :=
    h 0 (Nat.zero_le r)
  apply Nat.lt_of_not_ge
  intro many
  obtain ⟨d,hd,le,hit⟩ := passes x first.2.1 (by omega) (fun i hi => (h i hi).1)
  exact bad d hd le hit

/-- If (6q)^(2r) ≤ K, one can stay within r + √K extra bits of K.
All states of the window satisfy the width estimate simultaneously. -/
theorem square_window (reg : Presented q R) (tr : Trans R)
    (wf : WellFounded (Edge R)) {B r K : Nat} (pos : 0 < B) (start : width B < K)
    (room : (6*q)^(2*r) ≤ K) :
    ∃ x, (∀ i, i ≤ r → B < atTime x i ∧ K ≤ width (atTime x i) ∧
        (width (atTime x i) - (K+r))^2 ≤ K) ∧ Misses R x r := by
  obtain ⟨x,h,bad⟩ := six_state_bound (r:=r) reg tr wf pos start
  refine ⟨x,?_,bad⟩
  intro i hi
  obtain ⟨above,lo,up⟩ := h i hi
  rw [Nat.mul_comm 2 r,Nat.pow_mul] at room
  exact ⟨above,lo,Nat.le_trans (Nat.pow_le_pow_left (by omega) 2) room⟩

private theorem width_bound (x : Nat) : x < 2^width x := by
  by_cases z : x = 0
  · subst x; exact Nat.two_pow_pos _
  have := width_pos.mpr (Nat.pos_of_ne_zero z)
  exact Nat.lt_pow_two_of_testBit x fun i hi =>
    (top x (width x-1) (by omega)).2 i (by omega)

/-- For every cutoff B and every requested seed threshold N, some
x > N admits no drop during r ticks, where log₂(log₂ x) rounded down
is strictly less than r times the bit length of 24q. -/
theorem loglog_wait (reg : Presented q R) (tr : Trans R)
    (wf : WellFounded (Edge R)) {B : Nat} (pos : 0 < B) (N : Nat) :
    ∃ x r, N < x ∧ 0 < r ∧ x.log2.log2 < width (24*q) * r ∧
      (∀ i, i ≤ r → B < atTime x i) ∧
      (∀ d, 0 < d → d ≤ r → ¬R x (atTime x d)) := by
  have hq : 0 < q := by
    obtain ⟨_,D,_⟩ := reg
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) D.init.isLt
  let r := width B + width N + 1
  have hr : 0 < r := by unfold r; omega
  have large : r < (6*q)^r :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega) r)
  have start : width B < (6*q)^r := by unfold r at *; omega
  obtain ⟨x,h,bad⟩ := six_state_bound (r:=r) reg tr wf pos start
  have first : B < x ∧ (6*q)^r ≤ width x ∧ width x ≤ (6*q)^r+r+(6*q)^r-1 :=
    h 0 (Nat.zero_le r)
  have big : N < x := by
    apply Nat.lt_of_not_ge
    intro le
    have := width_mono le
    unfold r at *
    omega
  refine ⟨x,r,big,hr,?_,fun i hi => (h i hi).1,bad⟩
  have low : x.log2 < width x := (Nat.log2_lt (by omega : x ≠ 0)).mpr (width_bound x)
  have scale : 4 ≤ 4^r := Nat.pow_le_pow_right (by decide : 0 < 4) hr
  have bound : x.log2 < 2^(width (24*q) * r) := by
    calc
      _ < 4 * (6*q)^r := by omega
      _ ≤ 4^r * (6*q)^r := Nat.mul_le_mul_right _ scale
      _ = (24*q)^r := by rw [← Nat.mul_pow,← Nat.mul_assoc]
      _ ≤ 2^(width (24*q) * r) := by
        rw [Nat.pow_mul]
        exact Nat.pow_le_pow_left (Nat.le_of_lt (width_bound _)) _
  by_cases zero : x.log2 = 0
  · rw [zero]
    exact Nat.mul_pos (width_pos.mpr (by omega)) hr
  exact (Nat.log2_lt zero).mpr bound

end SmallMachineRank
