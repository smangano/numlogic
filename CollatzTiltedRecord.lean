import CollatzTiltedWidth

/-!
# A full-width test after the last 7/13 record

If the post-crest trajectory has not descended by clock 5r, its last
minimum of 13 times the odd count minus 7 times the clock occurs before
4r. The ordinary carry bound identifies the odd state there exactly.
There is enough time left for every prefix through its full binary width.
-/

namespace CollatzTiltedRecord

open CollatzDescent CollatzRunDescent CollatzCoefficient
open CollatzTiltedCarry CollatzTiltedWidth

def TiltedRecord (n t : Nat) : Prop :=
  ∀ j ≤ t, 13 * oddCount n t + 7*j ≤ 13 * oddCount n j + 7*t

def tiltedWindow (m t : Nat) : Nat :=
  2 * ((4 * 3^m + 2^t) / (8 * 2^t)) + 1

/-- The latest minimizing clock makes every subsequent comparison strict. -/
theorem exists_last_tilted_record (n T : Nat) :
    ∃ t ≤ T, TiltedRecord n t ∧
      ∀ v, t < v → v ≤ T → 13 * oddCount n t + 7*v < 13 * oddCount n v + 7*t := by
  induction T with
  | zero =>
    refine ⟨0, by decide, ?_, ?_⟩
    · intro j hj
      have : j = 0 := by omega
      subst j
      omega
    · intro v hv hv'
      omega
  | succ T ih =>
    obtain ⟨t, ht, record, later⟩ := ih
    by_cases newMin : 13 * oddCount n (T+1) + 7*t ≤ 13 * oddCount n t + 7*(T+1)
    · refine ⟨T+1, Nat.le_refl _, ?_, ?_⟩
      · intro j hj
        by_cases early : j ≤ t
        · have := record j early
          omega
        · by_cases mid : j ≤ T
          · have := later j (by omega) mid
            omega
          · have : j = T+1 := by omega
            subst j
            omega
      · intro v hv hv'
        omega
    · refine ⟨t, by omega, record, ?_⟩
      intro v hv hv'
      by_cases old : v ≤ T
      · exact later v hv old
      · have : v = T+1 := by omega
        subst v
        omega

private theorem first_even (r : Nat) : oddCount (3^r-1) 1 = 0 := by
  have hm : 3^r % 2 = 1 := by
    rw [Nat.pow_mod, show 3 % 2 = 1 by decide, Nat.one_pow]
  have even : (3^r-1) % 2 = 0 := by omega
  simp [oddCount, even]

private theorem half_scale (s t : Nat) (gap : 13*s + 7 ≤ 7*t) :
    2 * 3^s ≤ 2^t := by
  apply (Nat.pow_le_pow_iff_left (by decide : 13 ≠ 0)).mp
  rw [Nat.mul_pow, ← Nat.pow_mul]
  calc
    _ ≤ 2^13 * 3^(7*(t-1)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ 2^13 * 2^(13*(t-1)) := by
      rw [Nat.pow_mul, Nat.pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← Nat.pow_add, ← Nat.pow_mul, show 13+13*(t-1) = t*13 by omega]

private theorem round_odd (x A B D T : Nat) (odd : x % 2 = 1)
    (eq : T*x + D = A+B) (small : 4*B < 5*T) (gap : 2*D ≤ T) :
    x = 2 * ((4*A+T) / (8*T)) + 1 := by
  let q := x/2
  have split : x = 2*q + 1 := by dsimp [q]; omega
  have product : 2*(q*T) + T + D = A+B := by
    rw [← eq, split, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm T, Nat.mul_comm T q]
  have quotient : (4*A + T) / (8*T) = q := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_left_comm q 8 T]
      omega
    · rw [Nat.mul_left_comm (q+1) 8 T, Nat.add_mul q 1 T, Nat.one_mul]
      omega
  rw [quotient]
  exact split

/-- At a noninitial record, the first even step pays for the difference
between the actual crest and the pure power of three. -/
theorem tilted_odd_exact (r t : Nat) (positive : 1 ≤ t)
    (record : TiltedRecord (3^r-1) t) (odd : iterate (3^r-1) t % 2 = 1) :
    iterate (3^r-1) t = tiltedWindow (r + oddCount (3^r-1) t) t := by
  let n := 3^r-1
  let s := oddCount n t
  have cmp := record 1 positive
  rw [first_even] at cmp
  have gap : 2 * 3^s ≤ 2^t := half_scale _ _ (by dsimp [s, n]; omega)
  have leading : 3^s * n + 3^s = 3^(r+s) := by
    have base : n.succ = 3^r := Nat.sub_add_cancel (Nat.pow_pos (by decide))
    rw [← Nat.mul_succ, base, Nat.pow_add, Nat.mul_comm]
  have eq : 2^t * iterate n t + 3^s = 3^(r+s) + carry n t := by
    rw [iterate_with_carry, Nat.add_right_comm, ← leading]
  exact round_odd _ _ _ _ _ odd eq (tilted_record_bound n t record) gap

/-- A failed descent forces a specific rounded cut to stay strictly above
the 7/13 line throughout its own binary width. -/
theorem tilted_reduction (r : Nat) (large : 13 ≤ r)
    (stays : ∀ i ≤ 5*r, 2^r-1 ≤ iterate (3^r-1) i) :
    ∃ t m x w : Nat, 1 ≤ t ∧ t < 4*r ∧ m = r + oddCount (3^r-1) t ∧
      13*m < 41*r ∧ x = iterate (3^r-1) t ∧ x % 2 = 1 ∧ x = tiltedWindow m t ∧
      w = x.log2 + 1 ∧ r ≤ w ∧ w ≤ 5*r-t ∧
      (∀ j, 0 < j → j ≤ w → 7*j < 13 * oddCount x j) ∧ TiltedRecord (3^r-1) t := by
  let n := 3^r-1
  obtain ⟨t, upper, record, later⟩ := exists_last_tilted_record n (5*r)
  have first : oddCount n 1 = 0 := first_even r
  have start : 1 ≤ t := by
    by_cases h : 1 ≤ t
    · exact h
    · have := later 1 (by omega) (by omega)
      omega
  have cmp := record 1 start
  have count : 13 * oddCount n t ≤ 7*t := by omega
  let x := iterate n t
  have high : 2^r-1 ≤ x := stays t upper
  obtain ⟨early, fits⟩ := tilted_width r t large count (tilted_record_bound n t record) high
  have surplus (j : Nat) (pos : 0 < j) (hj : j ≤ 5*r-t) : 7*j < 13 * oddCount x j := by
    have strict := later (t+j) (by omega) (by omega)
    rw [oddCount_add_steps n t j] at strict
    dsimp only [x]
    omega
  have odd : x % 2 = 1 := by
    have h := surplus 1 (by decide) (by omega)
    by_cases even : x % 2 = 0
    · simp [oddCount, even] at h
    · omega
  have lo : r ≤ x.log2+1 := by
    have h : x < 2^(x.log2+1) := Nat.lt_log2_self
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hi : x.log2+1 ≤ 5*r-t := (Nat.log2_lt (by omega : x ≠ 0)).mpr fits
  refine ⟨t, r + oddCount n t, x, x.log2+1, start, early, rfl, by omega, rfl, odd,
    tilted_odd_exact r t start record odd, rfl, lo, hi, ?_, record⟩
  exact fun j pos hj => surplus j pos (Nat.le_trans hj hi)

end CollatzTiltedRecord
