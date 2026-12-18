import Lattice2465Base

/-!
A return of the whole tuple determines the fraction on that segment.
Neither endpoint has to be time zero and neither period has to be least.
-/

namespace Lattice2465

variable {n : Nat}

/-- Equal tuples make the same subsequent choices, so they accumulate
the same number of A ticks in each following window of length k. -/
private theorem shift (c : Cycle n) {s t : Nat} (h : c.v s = c.v t) (k : Nat) :
    c.v (s+k) = c.v (t+k) ∧ c.a (s+k) + c.a t = c.a (t+k) + c.a s := by
  induction k with
  | zero => exact ⟨h, Nat.add_comm _ _⟩
  | succ k ih =>
    have b : c.active (s+k) = c.active (t+k) := by
      simp only [Bool.eq_iff_iff, c.branch, ih.1]
    rw [← Nat.add_assoc, ← Nat.add_assoc t k]
    constructor
    · funext i
      rw [c.step, c.step, b, ih.1]
    · rw [c.count, c.count (t+k), b]
      omega

theorem period_add (c : Cycle n) (t : Nat) :
    c.a (t + c.period) = c.a t + c.a c.period := by
  have h : c.v c.period = c.v 0 := by simpa using c.periodic 0
  have e := (shift c h t).2
  rw [Nat.add_comm c.period, c.count0, Nat.zero_add, Nat.add_zero] at e
  exact e

private theorem period_mul (c : Cycle n) (k : Nat) :
    c.a (c.period * k) = c.a c.period * k := by
  induction k with
  | zero => simp [c.count0]
  | succ k ih => rw [Nat.mul_succ, period_add, ih, Nat.mul_succ]

/-- Add k copies of the count identity, one return at a time.
Writing it with additions avoids ordering the return times s and t. -/
private theorem shift_mul (c : Cycle n) {s t : Nat} (h : c.v s = c.v t) (k u : Nat) :
    c.a (k*s + u) + k*c.a t = c.a (k*t + u) + k*c.a s := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have e := (shift c h (k*s + u)).2
    have f := ih (t + u)
    simp only [Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] at e f ⊢
    omega

/-- A repeat forces the prescribed ratio even if it starts at a later phase.
Set k to the cycle period, so that k*s and k*t are whole numbers of periods. -/
theorem repeat_ratio (c : Cycle n) (ratio : ExactRatio c) {s t : Nat} (h : c.v s = c.v t) :
    65 * c.a t + 41 * s = 65 * c.a s + 41 * t := by
  unfold ExactRatio at ratio
  have e := shift_mul c h c.period 0
  rw [Nat.add_zero, Nat.add_zero, period_mul, period_mul] at e
  have scaled := congrArg (65 * ·) e
  simp only [Nat.mul_add, ← Nat.mul_assoc, ratio] at scaled
  apply Nat.eq_of_mul_eq_mul_left c.pos
  simp only [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm c.period 65, Nat.mul_comm c.period 41]
  omega

end Lattice2465
