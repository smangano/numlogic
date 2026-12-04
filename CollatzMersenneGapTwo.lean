import CollatzOddMersenneBasics

/-!
# The two-clock join for consecutive Mersenne exponents

For an odd exponent `p`, the Mersenne start `2^p-1` first reaches
`3^p-1`.  Its next two branches are even, odd.  The next Mersenne start
`2^(p+1)-1` first reaches `3^(p+1)-1`; its next two branches are both even.
The two suffixes have the same endpoint, and the complete words have the
same number of odd branches.
-/

namespace CollatzMersenneGapTwo

open CollatzDescent CollatzRunDescent CollatzOddMersenneBasics

private theorem consecutive_peak_factor (t : Nat) :
    ∃ m,
      3 ^ (2 * t + 1) - 1 = 2 * (1 + 2 * m) ∧
      3 ^ (2 * t + 2) - 1 = 4 * (3 * m + 2) := by
  obtain ⟨d, hfactor, hodd⟩ := odd_three_pow_sub_one_factor t
  let m := d / 2
  have hd : d = 1 + 2 * m := by
    dsimp [m]
    exact (hodd ▸ Nat.mod_add_div d 2).symm
  refine ⟨m, ?_, ?_⟩
  · rw [hfactor, hd]
  · have hpos : 0 < 3 ^ (2 * t + 1) := Nat.pow_pos (by decide)
    have hp : 3 ^ (2 * t + 1) = 2 * (1 + 2 * m) + 1 := by
      omega
    have hexp : 2 * t + 2 = (2 * t + 1) + 1 := by omega
    rw [hexp, Nat.pow_succ, hp]
    omega

/-- After their initial all-odd runs, the odd exponent and its successor
join in two further clocks: `EO` on the lower peak and `EE` on the upper. -/
theorem odd_mersenne_next_exponent_join (t : Nat) :
    iterate (2 ^ (2 * t + 1) - 1) (2 * t + 1 + 2) =
      iterate (2 ^ (2 * t + 2) - 1) (2 * t + 2 + 2) := by
  obtain ⟨m, hlower, hupper⟩ := consecutive_peak_factor t
  have lowerPeak :
      iterate (2 ^ (2 * t + 1) - 1) (2 * t + 1) =
        3 ^ (2 * t + 1) - 1 := by
    simpa using iterate_two_pow_mul_sub_one 1 (2 * t + 1) (by decide)
  have upperPeak :
      iterate (2 ^ (2 * t + 2) - 1) (2 * t + 2) =
        3 ^ (2 * t + 2) - 1 := by
    simpa using iterate_two_pow_mul_sub_one 1 (2 * t + 2) (by decide)
  have lowerSuffix : iterate (2 * (1 + 2 * m)) 2 = 3 * m + 2 := by
    change step (step (2 * (1 + 2 * m))) = 3 * m + 2
    rw [step_two_mul, step_one_add_two_mul]
  have hfour : 4 * (3 * m + 2) = 2 ^ 2 * (3 * m + 2) := by
    simp
  calc
    iterate (2 ^ (2 * t + 1) - 1) (2 * t + 1 + 2) =
        iterate (iterate (2 ^ (2 * t + 1) - 1) (2 * t + 1)) 2 :=
      iterate_add_steps _ _ _
    _ = iterate (3 ^ (2 * t + 1) - 1) 2 := by rw [lowerPeak]
    _ = iterate (2 * (1 + 2 * m)) 2 := by rw [hlower]
    _ = 3 * m + 2 := lowerSuffix
    _ = iterate (2 ^ 2 * (3 * m + 2)) 2 :=
      (iterate_two_pow_mul (3 * m + 2) 2).symm
    _ = iterate (4 * (3 * m + 2)) 2 := by rw [hfour]
    _ = iterate (3 ^ (2 * t + 2) - 1) 2 := by rw [hupper]
    _ = iterate (iterate (2 ^ (2 * t + 2) - 1) (2 * t + 2)) 2 := by
      rw [upperPeak]
    _ = iterate (2 ^ (2 * t + 2) - 1) (2 * t + 2 + 2) :=
      (iterate_add_steps _ _ _).symm

/-- The joined words also have the same affine slope: each complete word
encounters exactly `p+1` odd values. -/
theorem odd_mersenne_next_exponent_oddCounts (t : Nat) :
    oddCount (2 ^ (2 * t + 1) - 1) (2 * t + 1 + 2) = 2 * t + 2 ∧
      oddCount (2 ^ (2 * t + 2) - 1) (2 * t + 2 + 2) = 2 * t + 2 := by
  obtain ⟨m, hlower, hupper⟩ := consecutive_peak_factor t
  have lowerPeak :
      iterate (2 ^ (2 * t + 1) - 1) (2 * t + 1) =
        3 ^ (2 * t + 1) - 1 := by
    simpa using iterate_two_pow_mul_sub_one 1 (2 * t + 1) (by decide)
  have upperPeak :
      iterate (2 ^ (2 * t + 2) - 1) (2 * t + 2) =
        3 ^ (2 * t + 2) - 1 := by
    simpa using iterate_two_pow_mul_sub_one 1 (2 * t + 2) (by decide)
  have lowerPrefix :
      oddCount (2 ^ (2 * t + 1) - 1) (2 * t + 1) = 2 * t + 1 := by
    simpa using oddCount_two_pow_mul_sub_one 1 (2 * t + 1) (by decide)
  have upperPrefix :
      oddCount (2 ^ (2 * t + 2) - 1) (2 * t + 2) = 2 * t + 2 := by
    simpa using oddCount_two_pow_mul_sub_one 1 (2 * t + 2) (by decide)
  constructor
  · rw [oddCount_add_steps, lowerPrefix, lowerPeak, hlower]
    change 2 * t + 1 + oddCount (2 * (1 + 2 * m)) 2 = 2 * t + 2
    simp [oddCount]
  · rw [oddCount_add_steps, upperPrefix, upperPeak, hupper]
    change 2 * t + 2 + oddCount (2 ^ 2 * (3 * m + 2)) 2 = 2 * t + 2
    have hform : 2 ^ 2 * (3 * m + 2) = 2 * (2 * (3 * m + 2)) := by
      simp only [Nat.reducePow]
      omega
    rw [hform]
    simp [oddCount]

/-- Bundled endpoint and odd-count equality for the consecutive-exponent
two-clock join. -/
theorem odd_mersenne_next_exponent_join_with_slope (t : Nat) :
    iterate (2 ^ (2 * t + 1) - 1) (2 * t + 1 + 2) =
        iterate (2 ^ (2 * t + 2) - 1) (2 * t + 2 + 2) ∧
      oddCount (2 ^ (2 * t + 1) - 1) (2 * t + 1 + 2) =
        oddCount (2 ^ (2 * t + 2) - 1) (2 * t + 2 + 2) := by
  refine ⟨odd_mersenne_next_exponent_join t, ?_⟩
  obtain ⟨hl, hu⟩ := odd_mersenne_next_exponent_oddCounts t
  omega

/-- Condition-form wrapper: for every odd exponent `p`, the two complete
Mersenne words join after `p+2` and `p+3` clocks respectively. -/
theorem odd_exponent_mersenne_gap_two_join (p : Nat) (hp : p % 2 = 1) :
    iterate (2 ^ p - 1) (p + 2) =
      iterate (2 ^ (p + 1) - 1) (p + 3) := by
  have hpform : p = 2 * (p / 2) + 1 := by
    have hdivision := Nat.mod_add_div p 2
    omega
  have h := odd_mersenne_next_exponent_join (p / 2)
  rw [hpform]
  have hsucc : 2 * (p / 2) + 1 + 1 = 2 * (p / 2) + 2 := by omega
  have htime : 2 * (p / 2) + 1 + 3 = 2 * (p / 2) + 2 + 2 := by omega
  rw [hsucc, htime]
  exact h

/-- For odd `p`, both sides of the two-clock join encounter exactly `p+1`
odd values, so their affine coefficients agree as well as their endpoints. -/
theorem odd_exponent_mersenne_gap_two_oddCounts (p : Nat) (hp : p % 2 = 1) :
    oddCount (2 ^ p - 1) (p + 2) = p + 1 ∧
      oddCount (2 ^ (p + 1) - 1) (p + 3) = p + 1 := by
  have hpform : p = 2 * (p / 2) + 1 := by
    have hdivision := Nat.mod_add_div p 2
    omega
  have h := odd_mersenne_next_exponent_oddCounts (p / 2)
  rw [hpform]
  have hsucc : 2 * (p / 2) + 1 + 1 = 2 * (p / 2) + 2 := by omega
  have htime : 2 * (p / 2) + 1 + 3 = 2 * (p / 2) + 2 + 2 := by omega
  rw [hsucc, htime]
  exact h

/-- Direct odd-exponent form bundling endpoint and coefficient equality. -/
theorem odd_exponent_mersenne_gap_two_join_with_slope
    (p : Nat) (hp : p % 2 = 1) :
    iterate (2 ^ p - 1) (p + 2) =
        iterate (2 ^ (p + 1) - 1) (p + 3) ∧
      oddCount (2 ^ p - 1) (p + 2) =
        oddCount (2 ^ (p + 1) - 1) (p + 3) := by
  refine ⟨odd_exponent_mersenne_gap_two_join p hp, ?_⟩
  obtain ⟨hl, hu⟩ := odd_exponent_mersenne_gap_two_oddCounts p hp
  omega

end CollatzMersenneGapTwo
