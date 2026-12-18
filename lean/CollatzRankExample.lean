import CollatzHankelGrowth

/-!
# A family of finite high-order prefixes

A single departure from geometric forcing already forces high recurrence
order. Here the seed grows with the horizon, so the example does not
give sustained growth from a fixed integer.
-/

namespace CollatzRankExample

open CollatzDescent CollatzDyadicGuard CollatzHankelBox CollatzHankelGrowth

private theorem next (x t : Nat) : state false x (t+1) = step (state false x t) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => exact ih (step x)

private theorem run_formula (m i : Nat) (hi : i ≤ m) :
    state false (2^m-1) i + 1 = 3^i * 2^(m-i) := by
  induction i with
  | zero =>
    simp [state, run, Nat.sub_add_cancel (Nat.two_pow_pos m)]
  | succ i ih =>
    have e := ih (by omega)
    rw [show m-i = m-(i+1)+1 by omega, Nat.pow_succ, ← Nat.mul_assoc] at e
    rw [next, step, Nat.pow_succ', Nat.mul_assoc]
    split <;> omega

private theorem odd (m i : Nat) (hi : i < m) : state false (2^m-1) i % 2 = 1 := by
  have e := run_formula m i (by omega)
  rw [show m-i = m-(i+1)+1 by omega, Nat.pow_succ, ← Nat.mul_assoc] at e
  omega

theorem forcing_before (m i : Nat) (hi : i < m) : forcing false (2^m-1) i = 2^i := by
  have eq : scale false (2^m-1) i = 2^i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [scale, ih (by omega), factor, odd m i (by omega), Nat.pow_succ']
      rfl
  simp [forcing, eq, digit, odd m i hi]

theorem forcing_at (m : Nat) : forcing false (2^m-1) m = 0 := by
  have e := run_formula m m (by omega)
  simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at e
  have h : 3^m % 2 = 1 := by rw [Nat.pow_mod]; simp
  have even : state false (2^m-1) m % 2 = 0 := by omega
  simp [forcing, digit, even]

private theorem double_dot (p : List Int) (f g : Nat → Nat)
    (h : ∀ i < p.length, g i = 2*f i) : dot p g = 2 * dot p f := by
  induction p generalizing f g with
  | nil => simp [dot]
  | cons c p ih =>
    rw [List.length_cons] at h
    rw [dot, dot, h 0 (by omega), Int.natCast_mul, show ((2 : Nat) : Int) = 2 by rfl,
      Int.mul_left_comm c, Int.mul_add,
      ih (fun j => f (j+1)) _ (fun j hj => h _ (by omega))]

/-- The input windows for outputs m−1 and m are proportional, but the
outputs are not. The coefficients may be arbitrary rationals. -/
theorem order_lower (m n r : Nat) (hn : m < n)
    (recurs : Recurs (forcing false (2^m-1)) r n) : m ≤ r := by
  apply Nat.le_of_not_lt
  intro small
  obtain ⟨q, c, ne, len, eq⟩ := recurs
  have a := eq (m-1-r) (by omega)
  have b := eq (m-r) (by omega)
  rw [show m-1-r+r = m-1 by omega, forcing_before m _ (by omega)] at a
  rw [show m-r+r = m by omega, forcing_at] at b
  have h (j : Nat) (hj : j < c.length) :
      forcing false (2^m-1) (m-r+j) = 2 * forcing false (2^m-1) (m-1-r+j) := by
    rw [forcing_before m _ (by omega), forcing_before m _ (by omega),
      show m-r+j = m-1-r+j+1 by omega, Nat.pow_succ']
  rw [double_dot _ _ _ h, ← a] at b
  have z : q * ((2^(m-1) : Nat) : Int) = 0 := by omega
  exact Nat.ne_of_gt (Nat.two_pow_pos _) (Int.natCast_eq_zero.mp
    ((Int.mul_eq_zero.mp z).resolve_left ne))

theorem lower (m t : Nat) :
    3^(min t m) * (2^m-1) ≤ 2^t * state false (2^m-1) t := by
  induction t with
  | zero => simp [state, run]
  | succ t ih =>
    rw [next, Nat.pow_succ, Nat.mul_assoc, step]
    by_cases h : t < m
    · rw [odd m t h, if_neg (by decide), Nat.min_eq_left h, Nat.pow_succ', Nat.mul_assoc]
      rw [Nat.min_eq_left (by omega : t ≤ m)] at ih
      exact Nat.le_trans (Nat.mul_le_mul_left 3 ih) (by
        rw [Nat.mul_left_comm 3]; exact Nat.mul_le_mul_left _ (by omega))
    · rw [Nat.min_eq_right (by omega : m ≤ t+1)]
      rw [Nat.min_eq_right (by omega : m ≤ t)] at ih
      exact Nat.le_trans ih (Nat.mul_le_mul_left _ (by split <;> omega))

/-- All clocks through 3k satisfy an exponential lower envelope with
base (9/8)^(1/3), including k clocks beyond the initial odd run. -/
theorem finite_growth (k t : Nat) (ht : t ≤ 3*k) :
    9^t * (2^(2*k)-1)^3 ≤ 8^t * (state false (2^(2*k)-1) t)^3 := by
  have h := Nat.pow_le_pow_left (lower (2*k) t) 3
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.pow_right_comm 2 t 3] at h
  apply Nat.le_trans _ h
  rw [show 9 = 3^2 by decide, ← Nat.pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end CollatzRankExample
