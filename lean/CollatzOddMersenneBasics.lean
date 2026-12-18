import CollatzRunDescent

/-!
# Odd Mersenne run identities

These are exact finite identities for the accelerated Collatz map. They make
no claim that the displayed families settle global convergence.
-/

namespace CollatzOddMersenneBasics

open CollatzDescent CollatzRunDescent

/-- Odd powers of three are `3` modulo `24`. The explicit witness is useful
for proving that the first post-run quotient is odd. -/
theorem three_pow_odd_eq_three_add_twenty_four_mul (t : Nat) :
    ∃ u, 3 ^ (2 * t + 1) = 3 + 24 * u := by
  induction t with
  | zero => exact ⟨0, by decide⟩
  | succ t ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨1 + 9 * u, ?_⟩
      have hexp : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
      rw [hexp, Nat.pow_add, hu]
      simp [Nat.pow_succ]
      omega

/-- For an odd exponent, `3^r-1` has exactly the displayed odd quotient
after removing one factor of two. -/
theorem odd_three_pow_sub_one_factor (t : Nat) :
    ∃ d, 3 ^ (2 * t + 1) - 1 = 2 * d ∧ d % 2 = 1 := by
  obtain ⟨u, hu⟩ := three_pow_odd_eq_three_add_twenty_four_mul t
  refine ⟨1 + 12 * u, ?_, ?_⟩
  · omega
  · have hform : 1 + 12 * u = 1 + 2 * (6 * u) := by omega
    rw [hform, Nat.add_mul_mod_self_left]

/-- Exact Mersenne cliff for every odd exponent `r = 2*t+1`: the first `r`
steps are odd, the next step halves `3^r-1`, and that quotient is odd. -/
theorem odd_mersenne_cliff (t : Nat) :
    iterate (2 ^ (2 * t + 1) - 1) (2 * t + 1 + 1) =
        (3 ^ (2 * t + 1) - 1) / 2 ∧
      ((3 ^ (2 * t + 1) - 1) / 2) % 2 = 1 := by
  obtain ⟨d, hfactor, hodd⟩ := odd_three_pow_sub_one_factor t
  have hrun : iterate (2 ^ (2 * t + 1) - 1) (2 * t + 1 + 1) = d := by
    simpa using iterate_odd_then_even_of_factor 1 (2 * t + 1) 1 d
      (by decide) (by simpa using hfactor)
  have hquot : (3 ^ (2 * t + 1) - 1) / 2 = d := by
    rw [hfactor]
    simp
  constructor
  · exact hrun.trans hquot.symm
  · rw [hquot]
    exact hodd

/-- Mersenne numbers with exponent `6*t+5` are `4` modulo `9`, with an
explicit quotient witness. -/
theorem mersenne_six_mul_add_five_factor (t : Nat) :
    ∃ h, 2 ^ (6 * t + 5) - 1 = 4 + 9 * h := by
  induction t with
  | zero => exact ⟨3, by decide⟩
  | succ t ih =>
      obtain ⟨h, hm⟩ := ih
      refine ⟨35 + 64 * h, ?_⟩
      have hexp : 6 * (t + 1) + 5 = (6 * t + 5) + 6 := by omega
      have hpos : 0 < 2 ^ (6 * t + 5) := Nat.pow_pos (by decide)
      have hp : 2 ^ (6 * t + 5) = 5 + 9 * h := by omega
      rw [hexp, Nat.pow_add, hp]
      simp [Nat.pow_succ]
      omega

theorem mersenne_mod_nine_of_six_mul_add_five (t : Nat) :
    (2 ^ (6 * t + 5) - 1) % 9 = 4 := by
  obtain ⟨h, hm⟩ := mersenne_six_mul_add_five_factor t
  rw [hm, Nat.add_mul_mod_self_left]

/-- Uniform smaller ancestor for every exponent `r = 6*t+5`. If
`M = 2^r-1` and `n = (8*M-5)/9`, then `n<M` and three accelerated Collatz
steps take `n` exactly to `M`. -/
theorem mersenne_smaller_ancestor_of_six_mul_add_five (t : Nat) :
    let M := 2 ^ (6 * t + 5) - 1
    let n := (8 * M - 5) / 9
    M % 9 = 4 ∧ n < M ∧ iterate n 3 = M := by
  dsimp only
  obtain ⟨h, hm⟩ := mersenne_six_mul_add_five_factor t
  have hnum : 8 * (2 ^ (6 * t + 5) - 1) - 5 = 9 * (3 + 8 * h) := by
    rw [hm]
    omega
  have hn : (8 * (2 ^ (6 * t + 5) - 1) - 5) / 9 = 3 + 8 * h := by
    rw [hnum]
    simp
  have hnform : 3 + 8 * h = 1 + 2 * (1 + 4 * h) := by omega
  have hstep₁ : step (3 + 8 * h) = 5 + 12 * h := by
    rw [hnform, step_one_add_two_mul]
    omega
  have hyform : 5 + 12 * h = 1 + 2 * (2 + 6 * h) := by omega
  have hstep₂ : step (5 + 12 * h) = 2 * (4 + 9 * h) := by
    rw [hyform, step_one_add_two_mul]
    omega
  have hiter : iterate ((8 * (2 ^ (6 * t + 5) - 1) - 5) / 9) 3 =
      2 ^ (6 * t + 5) - 1 := by
    rw [hn]
    change step (step (step (3 + 8 * h))) = 2 ^ (6 * t + 5) - 1
    rw [hstep₁, hstep₂, step_two_mul, hm]
  constructor
  · exact mersenne_mod_nine_of_six_mul_add_five t
  constructor
  · rw [hn, hm]
    omega
  · exact hiter

/-- Condition-form wrapper: every exponent congruent to `5` modulo `6` has
the same explicit smaller three-step ancestor. -/
theorem mersenne_smaller_ancestor_of_mod_six (r : Nat) (hr : r % 6 = 5) :
    let M := 2 ^ r - 1
    let n := (8 * M - 5) / 9
    5 ≤ r ∧ M % 9 = 4 ∧ n < M ∧ iterate n 3 = M := by
  let t := r / 6
  have hrEq : r = 6 * t + 5 := by
    dsimp [t]
    have hdivision := Nat.mod_add_div r 6
    omega
  rw [hrEq]
  have hmain := mersenne_smaller_ancestor_of_six_mul_add_five t
  dsimp only at hmain ⊢
  exact ⟨by omega, hmain⟩

end CollatzOddMersenneBasics
