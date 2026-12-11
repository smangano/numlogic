import CollatzPairCarry

/-!
# Five rows of the signed carry triangle detect a fixed integer seed

Write C(i,k) for the signed carry of the k pair bits beginning at i.
If C(i+1,k) = C(i,k) + C(i,k+1), the same identity propagates to the
octal rounding remainders, provided it also holds at width k+1.
They are nonnegative and at most 7. Five rows produce a coefficient
10, which forces the two middle remainders to be zero.
-/

namespace CollatzPairPascal

open CollatzBalancedPairs CollatzPairWindows CollatzPairCarry

def Pascal (e : Nat → Nat) (i k : Nat) : Prop :=
  carry e (i+1) k = carry e i k + carry e i (k+1)

/-- A single square can balance two nonzero rounding remainders. -/
theorem balanced (e : Nat → Nat) (i k : Nat) :
    Pascal e i k ↔ next8 e i k = next9 e i k := by
  unfold Pascal next8 next9
  omega

theorem bounded (e : Nat → Nat) (i k : Nat) :
    0 ≤ next8 e i k ∧ next8 e i k ≤ 7 := by
  unfold next8
  rw [carry]
  omega

/-- The forward difference of the word already has the Pascal law.
Subtract it from the carry recurrence to obtain the same law for
the (nonnegative) octal digits. -/
theorem spreads {e : Nat → Nat} {i k : Nat}
    (p : Pascal e i k) (q : Pascal e i (k+1)) :
    next8 e (i+1) k = next8 e i k + next8 e i (k+1) := by
  have d : diff e i (k+1) = diff e (i+1) k - diff e i k := rfl
  unfold Pascal at p q
  unfold next8
  omega

/-- Twenty local equalities in a triangle of row lengths 6,5,4,3,2.
This test requires no assumption that any integer orbit exists. -/
def Triangle (e : Nat → Nat) (i k : Nat) : Prop :=
  ∀ a < 5, ∀ b, a+b ≤ 5 → Pascal e (i+a) (k+b)

theorem binomial {e : Nat → Nat} {i k : Nat} (h : Triangle e i k) :
    next8 e (i+5) k =
      next8 e i k + 5 * next8 e i (k+1) + 10 * next8 e i (k+2) +
      10 * next8 e i (k+3) + 5 * next8 e i (k+4) + next8 e i (k+5) := by
  have row (a b : Nat) (room : a+b ≤ 4) :
      next8 e (i+(a+1)) (k+b) =
      next8 e (i+a) (k+b) + next8 e (i+a) (k+(b+1)) :=
    spreads (h a (by omega) b (by omega)) (h a (by omega) (b+1) (by omega))
  have row2 (a b : Nat) (room : a+b ≤ 3) :
      next8 e (i+(a+2)) (k+b) = next8 e (i+a) (k+b) +
      2 * next8 e (i+a) (k+(b+1)) + next8 e (i+a) (k+(b+2)) := by
    rw [row (a+1) b (by omega), row a b (by omega), row a (b+1) (by omega)]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega
  have row4 (b : Nat) (room : b ≤ 1) :
      next8 e (i+4) (k+b) = next8 e i (k+b) + 4 * next8 e i (k+(b+1)) +
      6 * next8 e i (k+(b+2)) + 4 * next8 e i (k+(b+3)) + next8 e i (k+(b+4)) := by
    rw [row2 2 b (by omega), row2 0 b (by omega), row2 0 (b+1) (by omega),
      row2 0 (b+2) (by omega)]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
    omega
  have top := row 4 0 (by decide)
  rw [row4 0 (by decide), row4 1 (by decide)] at top
  simp only [Nat.add_zero, Nat.reduceAdd] at top
  omega

theorem middle_zero {e : Nat → Nat} {i k : Nat} (h : Triangle e i k) :
    next8 e i (k+2) = 0 ∧ next8 e i (k+3) = 0 := by
  have := binomial h
  have := (bounded e (i+5) k).2
  have := (bounded e i k).1
  have := (bounded e i (k+1)).1
  have := (bounded e i (k+2)).1
  have := (bounded e i (k+3)).1
  have := (bounded e i (k+4)).1
  have := (bounded e i (k+5)).1
  omega

variable {w e : Nat → Nat} {n : Nat}

/-- Both actual endpoint quotients vanish when the two initial values
fit. Only the left endpoint of each of the two overlapping words is used. -/
theorem fits (h : Window w e n) (i k : Nat) (room : i+k < n)
    (l : w i < 8^k) (r : w (i+1) < 8^k) : Pascal e i k := by
  have a := read h i k (by omega)
  have b := read h (i+1) k (by omega)
  have c := read h i (k+1) (by omega)
  have big := Nat.lt_of_lt_of_le l
    (Nat.pow_le_pow_right (by decide : 0 < 8) (Nat.le_succ k))
  rw [Nat.div_eq_of_lt l] at a
  rw [Nat.div_eq_of_lt r] at b
  rw [Nat.div_eq_of_lt big, diff] at c
  unfold Pascal
  omega

/-- The Pascal region actually widens by at least 17 rows for each
additional ternary/binary group beyond the initial width. -/
theorem wedge (h : Path w e n) (b j i : Nat) (seed : w 0 + 1 ≤ 8^b)
    (inside : i+1 ≤ 17*j) (room : i+(b+j) < n) :
    Pascal e i (b+j) := by
  have fit (t : Nat) (ht : t ≤ i+1) : w t < 8^(b+j) := by
    have upper := (h.growth 0 t (by omega)).2
    rw [Nat.zero_add] at upper
    have exp : 9^t ≤ 8^t * 8^j := by
      have cmp : 9^(17*j) ≤ 8^(17*j) * 8^j := by
        rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
        exact Nat.pow_le_pow_left (by decide) _
      obtain ⟨k, eq⟩ := Nat.exists_eq_add_of_le (show t ≤ 17*j by omega)
      rw [eq, Nat.pow_add, Nat.pow_add, Nat.mul_right_comm] at cmp
      apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 8) (n := k))
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) k)) cmp
    have cmp := Nat.le_trans upper (Nat.mul_le_mul exp seed)
    rw [Nat.mul_assoc, Nat.mul_comm (8^j), ← Nat.pow_add] at cmp
    exact Nat.le_of_mul_le_mul_left cmp (Nat.pow_pos (by decide))
  exact fits ⟨h.bit,h.link⟩ i (b+j) room (fit i (by omega)) (fit (i+1) (by omega))

/-- For an infinite nonzero Boolean word, agreement of just five rows
eventually is necessary and sufficient. There are no unknown trajectory
values, divisibility tests or seed bounds on the right-hand side. -/
theorem five_rows (bits : ∀ j, e j ≤ 1) (one : ∃ j, e j = 1) :
    (∃ w, ∀ n, Path w e n) ↔ ∃ N, ∀ k ≥ N, ∀ i < 5, Pascal e i k := by
  constructor
  · rintro ⟨w,h⟩
    let b := w 0 + 1
    have seed : w 0 + 1 ≤ 8^b := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left (by decide) b)
    refine ⟨b+1, fun k hk i hi => ?_⟩
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ k by omega)
    exact wedge (h (i+(b+d)+1)) b d i seed (by omega) (by omega)
  · rintro ⟨N,law⟩
    apply (fixed_seed_iff bits one).mpr
    refine ⟨N+2, fun n hn => ?_⟩
    obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    rw [Nat.add_comm] at eq
    subst n
    have tri : Triangle e 0 k := fun a ha b _ => law (k+b) (by omega) _ (by omega)
    exact (middle_zero tri).1

end CollatzPairPascal
