import CollatzCoefficient

/-!
# A record-low bound for the shifted Collatz carry

The error in approximating the orbit of `3^r - 1` by its homogeneous
coefficient has a particularly simple recurrence: an odd step triples the
old error, while an even step adds the current power of two.  If the final
coefficient `3^s / 2^t` is a record low, every such addition contributes at
most `2^t` at the final scale.
-/

namespace CollatzSecondBlock

open CollatzDescent CollatzRunDescent

/-- The additive error after shifting both the input and the iterate by one. -/
def shiftedCarry (n : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 =>
      if iterate n t % 2 = 0 then shiftedCarry n t + 2 ^ t
      else 3 * shiftedCarry n t

private theorem twice_step (x : Nat) :
    2 * step x = stepScale x * x + x % 2 := by
  have split := Nat.mod_add_div x 2
  by_cases h : x % 2 = 0
  · simp [step, stepScale, h]
    omega
  · have hmod : x % 2 = 1 := by omega
    simp [step, stepScale, hmod]
    omega

/-- Exact shifted affine formula. -/
theorem iterate_add_one_with_shiftedCarry (n t : Nat) :
    2 ^ t * (iterate n t + 1) =
      3 ^ (oddCount n t) * (n + 1) + shiftedCarry n t := by
  induction t with
  | zero => simp [shiftedCarry]
  | succ t ih =>
      rw [iterate_add_steps n t 1, oddCount_add_steps n t 1]
      by_cases h : iterate n t % 2 = 0
      · have hstep : 2 * (step (iterate n t) + 1) = iterate n t + 2 := by
          have base := twice_step (iterate n t)
          simp [stepScale, h] at base
          omega
        simp only [oddCount, h, if_pos, Nat.zero_add, shiftedCarry]
        calc
          2 ^ (t + 1) * (step (iterate n t) + 1) =
              2 ^ t * (2 * (step (iterate n t) + 1)) := by
                rw [Nat.pow_succ]
                ac_rfl
          _ = 2 ^ t * (iterate n t + 2) := by rw [hstep]
          _ = 2 ^ t * (iterate n t + 1) + 2 ^ t := by
                rw [show iterate n t + 2 = (iterate n t + 1) + 1 by omega,
                  Nat.mul_add, Nat.mul_one]
          _ = (3 ^ oddCount n t * (n + 1) + shiftedCarry n t) + 2 ^ t := by
                rw [ih]
          _ = 3 ^ oddCount n t * (n + 1) +
              (shiftedCarry n t + 2 ^ t) := by omega
      · have hmod : iterate n t % 2 = 1 := by omega
        have hstep : 2 * (step (iterate n t) + 1) =
            3 * (iterate n t + 1) := by
          have base := twice_step (iterate n t)
          simp [stepScale, hmod] at base
          omega
        simp only [oddCount, hmod, shiftedCarry]
        calc
          2 ^ (t + 1) * (step (iterate n t) + 1) =
              2 ^ t * (2 * (step (iterate n t) + 1)) := by
                rw [Nat.pow_succ]
                ac_rfl
          _ = 2 ^ t * (3 * (iterate n t + 1)) := by rw [hstep]
          _ = 3 * (2 ^ t * (iterate n t + 1)) := by ac_rfl
          _ = 3 * (3 ^ oddCount n t * (n + 1) + shiftedCarry n t) := by
                rw [ih]
          _ = (3 ^ oddCount n t * 3) * (n + 1) +
              3 * shiftedCarry n t := by rw [Nat.mul_add]; ac_rfl
          _ = 3 ^ (oddCount n t + 1) * (n + 1) +
              3 * shiftedCarry n t := by rw [Nat.pow_succ]

private theorem oddCount_prefix_le (n j t : Nat) (hjt : j ≤ t) :
    oddCount n j ≤ oddCount n t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjt
  rw [oddCount_add_steps]
  omega

/-- At every prefix, the record-low hypothesis pays for the accumulated
shifted carry when it is transported to the final odd scale. -/
theorem shiftedCarry_record_bound (n t : Nat)
    (record : ∀ j ≤ t,
      3 ^ (oddCount n t) * 2 ^ j ≤
        3 ^ (oddCount n j) * 2 ^ t) :
    shiftedCarry n t ≤ t * 2 ^ t := by
  have weighted : ∀ j ≤ t,
      3 ^ (oddCount n t - oddCount n j) * shiftedCarry n j ≤
        j * 2 ^ t := by
    intro j hj
    induction j with
    | zero => simp [shiftedCarry]
    | succ j ih =>
        have hjt : j ≤ t := by omega
        have hcount : oddCount n j ≤ oddCount n t :=
          oddCount_prefix_le n j t hjt
        have ih' := ih hjt
        have hrecord := record j hjt
        have hscale :
            3 ^ (oddCount n t - oddCount n j) * 2 ^ j ≤ 2 ^ t := by
          have hpow :
              3 ^ (oddCount n j) * 3 ^ (oddCount n t - oddCount n j) =
                3 ^ (oddCount n t) := by
            rw [← Nat.pow_add, Nat.add_sub_of_le hcount]
          rw [← hpow, Nat.mul_assoc] at hrecord
          exact Nat.le_of_mul_le_mul_left hrecord (Nat.pow_pos (by decide))
        rw [oddCount_add_steps n j 1]
        by_cases h : iterate n j % 2 = 0
        · simp [shiftedCarry, oddCount, h]
          calc
            3 ^ (oddCount n t - oddCount n j) *
                (shiftedCarry n j + 2 ^ j) =
                3 ^ (oddCount n t - oddCount n j) * shiftedCarry n j +
                  3 ^ (oddCount n t - oddCount n j) * 2 ^ j := by
                    rw [Nat.mul_add]
            _ ≤ j * 2 ^ t + 2 ^ t := Nat.add_le_add ih' hscale
            _ = (j + 1) * 2 ^ t := by
              rw [Nat.add_mul]
              simp
        · have hmod : iterate n j % 2 = 1 := by omega
          simp [shiftedCarry, oddCount, hmod]
          have hsub :
              oddCount n t - (oddCount n j + 1) + 1 =
                oddCount n t - oddCount n j := by
            have hsCount : oddCount n (j + 1) = oddCount n j + 1 := by
              rw [oddCount_add_steps n j 1]
              simp [oddCount, hmod]
            have : oddCount n j + 1 ≤ oddCount n t := by
              have hs : j + 1 ≤ t := by omega
              have hprefix := oddCount_prefix_le n (j + 1) t hs
              rwa [hsCount] at hprefix
            omega
          calc
            3 ^ (oddCount n t - (oddCount n j + 1)) *
                (3 * shiftedCarry n j) =
                3 ^ (oddCount n t - oddCount n j) * shiftedCarry n j := by
                  calc
                    _ = 3 ^ (oddCount n t - (oddCount n j + 1) + 1) *
                        shiftedCarry n j := by rw [Nat.pow_succ]; ac_rfl
                    _ = _ := by rw [hsub]
            _ ≤ j * 2 ^ t := ih'
            _ ≤ (j + 1) * 2 ^ t := Nat.mul_le_mul_right _ (by omega)
  have final := weighted t (Nat.le_refl t)
  simpa using final

/-- Exact shifted formula for the post-crest input. -/
theorem mersenne_shifted_exact (r t : Nat) :
    2 ^ t * (iterate (3 ^ r - 1) t + 1) =
      3 ^ (r + oddCount (3 ^ r - 1) t) +
        shiftedCarry (3 ^ r - 1) t := by
  have exact := iterate_add_one_with_shiftedCarry (3 ^ r - 1) t
  have hpos : 0 < (3 : Nat) ^ r := Nat.pow_pos (by decide)
  have hinput : 3 ^ r - 1 + 1 = 3 ^ r := Nat.sub_add_cancel (by omega)
  rw [hinput] at exact
  calc
    _ = 3 ^ oddCount (3 ^ r - 1) t * 3 ^ r +
        shiftedCarry (3 ^ r - 1) t := exact
    _ = _ := by
      rw [← Nat.pow_add]
      congr 2
      omega

/-- Record-low reduction for the post-crest input `3^r - 1`. -/
theorem mersenne_record_low_error (r t : Nat)
    (record : ∀ j ≤ t,
      3 ^ (oddCount (3 ^ r - 1) t) * 2 ^ j ≤
        3 ^ (oddCount (3 ^ r - 1) j) * 2 ^ t) :
    3 ^ (r + oddCount (3 ^ r - 1) t) ≤
        2 ^ t * (iterate (3 ^ r - 1) t + 1) ∧
      2 ^ t * (iterate (3 ^ r - 1) t + 1) ≤
        3 ^ (r + oddCount (3 ^ r - 1) t) + t * 2 ^ t := by
  have exact := mersenne_shifted_exact r t
  have bound := shiftedCarry_record_bound (3 ^ r - 1) t record
  constructor
  · rw [exact]
    exact Nat.le_add_right _ _
  · rw [exact]
    exact Nat.add_le_add_left bound _

/-- Difference form of `mersenne_record_low_error`. -/
theorem mersenne_record_low_error_sub (r t : Nat)
    (record : ∀ j ≤ t,
      3 ^ (oddCount (3 ^ r - 1) t) * 2 ^ j ≤
        3 ^ (oddCount (3 ^ r - 1) j) * 2 ^ t) :
    0 ≤ 2 ^ t * (iterate (3 ^ r - 1) t + 1) -
        3 ^ (r + oddCount (3 ^ r - 1) t) ∧
      2 ^ t * (iterate (3 ^ r - 1) t + 1) -
        3 ^ (r + oddCount (3 ^ r - 1) t) ≤ t * 2 ^ t := by
  have exact := mersenne_shifted_exact r t
  have bound := shiftedCarry_record_bound (3 ^ r - 1) t record
  rw [exact, Nat.add_sub_cancel_left]
  exact ⟨Nat.zero_le _, bound⟩

/-- The shifted iterate is the integer floor of its homogeneous main term,
up to an integer error between zero and `t + 1`. -/
theorem mersenne_record_low_floor (r t : Nat)
    (record : ∀ j ≤ t,
      3 ^ (oddCount (3 ^ r - 1) t) * 2 ^ j ≤
        3 ^ (oddCount (3 ^ r - 1) j) * 2 ^ t) :
    ∃ d ≤ t + 1,
      iterate (3 ^ r - 1) t + 1 =
        3 ^ (r + oddCount (3 ^ r - 1) t) / 2 ^ t + d := by
  let A := 3 ^ (r + oddCount (3 ^ r - 1) t)
  let D := 2 ^ t
  let Y := iterate (3 ^ r - 1) t + 1
  have bounds := mersenne_record_low_error r t record
  change A ≤ D * Y ∧ D * Y ≤ A + t * D at bounds
  have dPos : 0 < D := Nat.pow_pos (by decide)
  have split := Nat.mod_add_div A D
  have remLt : A % D < D := Nat.mod_lt A dPos
  have quotientScaled : D * (A / D) ≤ A := by omega
  have floorLe : A / D ≤ Y :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans quotientScaled bounds.1) dPos
  have nextScaled : A + t * D < D * (A / D + t + 1) := by
    calc
      A + t * D = (A % D + D * (A / D)) + t * D := by rw [split]
      _ < (D + D * (A / D)) + t * D := by omega
      _ = D * (A / D + t + 1) := by
        rw [Nat.mul_add, Nat.mul_add]
        simp
        ac_rfl
  have yLt : Y < A / D + t + 1 :=
    Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt bounds.2 nextScaled)
  refine ⟨Y - A / D, by omega, ?_⟩
  change Y = A / D + (Y - A / D)
  omega

/-- If the coefficient at every one of the next `D` times is strictly above
the coefficient at time `t`, then the intervening block has expanding
homogeneous slope. -/
theorem no_new_record_forces_odd_surplus (n t D : Nat) (hD : 0 < D)
    (higher : ∀ j, 0 < j → j ≤ D →
      3 ^ (oddCount n t) * 2 ^ (t + j) <
        3 ^ (oddCount n (t + j)) * 2 ^ t) :
    2 ^ D < 3 ^ (oddCount (iterate n t) D) := by
  have endpoint := higher D hD (Nat.le_refl D)
  have normalized :
      (3 ^ oddCount n t * 2 ^ t) * 2 ^ D <
        (3 ^ oddCount n t * 2 ^ t) *
          3 ^ oddCount (iterate n t) D := by
    calc
      _ = 3 ^ oddCount n t * 2 ^ (t + D) := by
        rw [Nat.pow_add]
        ac_rfl
      _ < 3 ^ oddCount n (t + D) * 2 ^ t := endpoint
      _ = _ := by
        rw [oddCount_add_steps, Nat.pow_add]
        ac_rfl
  exact Nat.lt_of_mul_lt_mul_left normalized

end CollatzSecondBlock
