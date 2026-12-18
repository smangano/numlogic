import CollatzWidthGrowth

/-!
# Counting words above the 7/13 threshold

Give an odd step weight 7 and an even step weight 6. Every extra bit
creates one extension of each kind. In width 13m this bounds the number
of words above the threshold by 7883^m out of 8192^m. The same estimate
applies to any subset, including seeds with no earlier return.
-/

namespace CollatzReturnDensity

open CollatzDescent CollatzRunDescent CollatzWidthGrowth

def weight (w a : Nat) : Nat := 7^oddCount a w * 6^(w-oddCount a w)

private theorem append_even (w a : Nat) (even : iterate a w % 2 = 0) :
    weight (w+1) a = 6 * weight w a := by
  have count : oddCount a (w+1) = oddCount a w := by
    rw [oddCount_add_steps]
    simp [oddCount, even]
  unfold weight
  rw [count, show w+1-oddCount a w = (w-oddCount a w)+1 by
    have := oddCount_le a w
    omega, Nat.pow_succ]
  ac_rfl

private theorem append_odd (w a : Nat) (odd : iterate a w % 2 ≠ 0) :
    weight (w+1) a = 7 * weight w a := by
  have count : oddCount a (w+1) = oddCount a w + 1 := by
    rw [oddCount_add_steps]
    simp [oddCount, odd]
  unfold weight
  rw [count, Nat.add_sub_add_right, Nat.pow_succ]
  ac_rfl

private theorem split_weight (w a : Nat) :
    weight (w+1) a + weight (w+1) (a+2^w) = 13 * weight w a := by
  have count : oddCount (a+2^w) w = oddCount a w := by
    simpa using oddCount_add_pow_mul a 1 w
  have same : weight w (a+2^w) = weight w a := by simp only [weight, count]
  have flip := prefix_next_parity_flips a w
  by_cases even : iterate a w % 2 = 0
  · rw [append_even _ _ even, append_odd w _ (by omega), same]
    omega
  · rw [append_odd _ _ even, append_even w _ (by omega), same]
    omega

private theorem sum_split (xs : List Nat) (w : Nat) :
    (xs.map (weight (w+1))).sum + (xs.map (fun a => weight (w+1) (a+2^w))).sum =
      13 * (xs.map (weight w)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := split_weight w a
    omega

theorem weight_sum (w : Nat) :
    ((List.range (2^w)).map (weight w)).sum = 13^w := by
  induction w with
  | zero => decide
  | succ w ih =>
    rw [show 2^(w+1) = 2^w+2^w by rw [Nat.pow_succ, Nat.mul_two],
      List.range_add, List.map_append, List.sum_append, List.map_map]
    simp only [Nat.add_comm (2^w)]
    change ((List.range (2^w)).map (weight (w+1))).sum +
      ((List.range (2^w)).map (fun a => weight (w+1) (a+2^w))).sum = _
    rw [sum_split, ih, Nat.pow_succ, Nat.mul_comm]

private theorem heavy (m a : Nat) (many : 7*m ≤ oddCount a (13*m)) :
    (7^7 * 6^6)^m ≤ weight (13*m) a := by
  let s := oddCount a (13*m)
  let d := s-7*m
  have limit : s ≤ 13*m := oddCount_le a (13*m)
  have oddSplit : 7*m+d = s := Nat.add_sub_of_le many
  have evenSplit : (13*m-s)+d = 6*m := by dsimp [d]; omega
  change (7^7 * 6^6)^m ≤ 7^s * 6^(13*m-s)
  calc
    _ = 7^(7*m)*6^(6*m) := by rw [Nat.pow_mul, Nat.pow_mul, Nat.mul_pow]
    _ = (7^(7*m)*6^d)*6^(13*m-s) := by rw [← evenSplit, Nat.pow_add]; ac_rfl
    _ ≤ (7^(7*m)*7^d)*6^(13*m-s) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) d))
    _ = _ := by rw [← Nat.pow_add, oddSplit]

private theorem mass (m : Nat) (xs : List Nat) :
    (7^7 * 6^6)^m * (xs.filter (fun a => decide (7*m < oddCount a (13*m)))).length ≤
      (xs.map (weight (13*m))).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases chosen : 7*m < oddCount a (13*m)
    · simp only [decide_eq_true chosen, if_true, List.length_cons, Nat.mul_add, Nat.mul_one]
      have := heavy m a (Nat.le_of_lt chosen)
      omega
    · simp only [decide_eq_false chosen, Bool.false_eq_true, if_false]
      omega

/-- A finite, purely integral exponential estimate. -/
theorem count_bound (m : Nat) :
    ((List.range (2^(13*m))).filter (fun a => decide (7*m < oddCount a (13*m)))).length ≤
      7883^m := by
  have h := mass m (List.range (2^(13*m)))
  rw [weight_sum, Nat.pow_mul 13] at h
  have le : (13^13)^m ≤ (7^7 * 6^6)^m * 7883^m := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) m
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h le) (Nat.pow_pos (by decide))

theorem eventually_rare (K : Nat) :
    ∃ M : Nat, ∀ m ≥ M,
      K * ((List.range (2^(13*m))).filter (fun a => decide (7*m < oddCount a (13*m)))).length
        < 2^(13*m) := by
  obtain ⟨M, small⟩ := larger_power_overtakes 7883 8192 K (by decide) (by decide)
  refine ⟨M, fun m le => ?_⟩
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left K (count_bound m))
  rw [Nat.pow_mul]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (by decide)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

theorem rare (K : Nat) :
    ∃ m : Nat, 0 < m ∧
      K * ((List.range (2^(13*m))).filter (fun a => decide (7*m < oddCount a (13*m)))).length
        < 2^(13*m) := by
  obtain ⟨M, bound⟩ := eventually_rare K
  exact ⟨M+1, Nat.succ_pos _, bound _ (Nat.le_succ _)⟩

end CollatzReturnDensity
