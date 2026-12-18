import CollatzBalancedRecord

/-!
# Necessary conditions for a cut before the first descent

A Mersenne crest is a unit modulo three, and the shortcut map preserves
this property. If descent has not yet occurred, the exact odd window at
the last balanced record must also be at least the original start. These
two tests and the exact deficit discard unnecessary cases in the score
criterion without assuming that every remaining cut is reachable.
-/

namespace CollatzReachableCut

open CollatzDescent CollatzBalancedRecord

theorem iterate_nonzero_mod_three (n t : Nat) (unit : n % 3 ≠ 0) :
    iterate n t % 3 ≠ 0 := by
  induction t generalizing n with
  | zero => exact unit
  | succ t ih =>
    rw [iterate_succ]
    apply ih
    unfold step
    split <;> omega

/-- The entire post-crest orbit avoids multiples of three. -/
theorem crest_nonzero_mod_three (r t : Nat) (pos : 0 < r) :
    iterate (3 ^ r - 1) t % 3 ≠ 0 := by
  apply iterate_nonzero_mod_three
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have power : 0 < (3 : Nat) ^ k := Nat.pow_pos (by decide)
  rw [Nat.pow_succ]
  omega

/-- The clock and the height force a shorter range than 4m ≤ 13r.
The rational approximation uses only the exact inequality 3^41 < 2^65. -/
theorem exponent_bound (r m u d : Nat) (large : 6 ≤ r) (lo : r ≤ m)
    (clock : u + 2 * r = 2 * m + d) (high : 2 ^ r - 1 ≤ oddWindow m u) :
    17 * m + 41 * d < 41 * (r + 1) := by
  let q := 3 ^ m / 2 ^ (u+1)
  have half : 2 ^ (r-1) ≤ 2 * q := by
    have big : 2 ^ 1 ≤ (2 : Nat) ^ (r-1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have expand : (2 : Nat) ^ r = 2 ^ (r-1) * 2 := by
      rw [← Nat.pow_succ, show (r-1).succ = r by omega]
    change 2 ^ r - 1 ≤ 2 * q + 1 at high
    omega
  have lower : 2 ^ (r-1+u) ≤ 3 ^ m := by
    calc
      _ = 2 ^ (r-1) * 2 ^ u := Nat.pow_add _ _ _
      _ ≤ 2 * q * 2 ^ u := Nat.mul_le_mul_right _ half
      _ = q * 2 ^ (u+1) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ _ := Nat.div_mul_le_self _ _
  have powers : (2 : Nat) ^ ((r-1+u)*41) < 2 ^ (65*m) := by
    rw [Nat.pow_mul, Nat.pow_mul 2 65]
    apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left lower 41)
    rw [← Nat.pow_mul, Nat.mul_comm m 41, Nat.pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp powers
  omega

/-- It suffices to control the score at cuts satisfying the height,
residue, and clock constraints with the actual positive deficit. -/
theorem descent_of_reachable_cut_bound (r : Nat) (large : 6 ≤ r)
    (test : ∀ m u L d : Nat, r ≤ m → 17 * m + 41 * d < 41 * (r + 1) → 1 ≤ u → 1 ≤ L →
      u + L = 5 * r → 1 ≤ d → u + 2 * r = 2 * m + d → r + 2 * d < 2 * L →
      2 ^ r - 1 ≤ oddWindow m u → oddWindow m u % 3 ≠ 0 →
      (∀ j, 0 < j → j ≤ L → j < 2 * oddCount (oddWindow m u) j) →
      28 * oddCount (oddWindow m u) L ≤ 15 * L + 2 * m + 15 * d) :
    ∃ t, t ≤ 5 * r ∧ iterate (3 ^ r - 1) t < 2 ^ r - 1 := by
  by_cases drop : ∃ t, t ≤ 5 * r ∧ iterate (3 ^ r - 1) t < 2 ^ r - 1
  · exact drop
  apply CollatzMersenneOddBudget.descent_of_odd_budget r large
  by_cases fail : 11 * r < 4 * oddCount (3 ^ r - 1) (5 * r)
  · obtain ⟨m, u, L, d, lo, start, len, deficit, clock, surplus, violation,
      _, pos, long, _, _, state⟩ := failure_last_balanced_record r large fail
    have high : 2 ^ r - 1 ≤ oddWindow m u := by
      rw [← state]
      exact Nat.le_of_not_gt fun below => drop ⟨u, by omega, below⟩
    have unit : oddWindow m u % 3 ≠ 0 := by
      rw [← state]
      exact crest_nonzero_mod_three r u (by omega)
    have upper := exponent_bound r m u d large lo clock high
    have bound := test m u L d lo upper start pos len deficit clock long
      high unit surplus
    exact False.elim (Nat.not_lt_of_ge bound violation)
  · omega

end CollatzReachableCut
