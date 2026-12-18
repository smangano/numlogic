import CollatzOddMersenneBasics

/-!
# A finite-time extremality property of odd Mersenne inputs

For an odd exponent `r`, the Mersenne input `2^r - 1` is strictly larger
after `r+2` accelerated Collatz steps than every smaller natural-number
input.  This is a finite trajectory comparison, not a convergence claim.
-/

namespace CollatzMersenneObstacle

open CollatzDescent CollatzRunDescent CollatzOddMersenneBasics

/-- An odd-count cannot exceed the number of inspected steps. -/
theorem oddCount_le_steps (n t : Nat) : oddCount n t ≤ t := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
      rw [oddCount_succ]
      by_cases h : n % 2 = 0
      · simp only [h, if_pos, Nat.zero_add]
        exact Nat.le_trans (ih (step n)) (Nat.le_succ t)
      · simp only [h, if_false]
        have hs := ih (step n)
        omega

/-- The shifted value grows by at most a factor `3/2` in one shortcut
step.  Equality holds on the odd branch. -/
theorem step_shift_le (n : Nat) :
    2 * (step n + 1) ≤ 3 * (n + 1) := by
  by_cases h : n % 2 = 0
  · simp [step, h]
    omega
  · have hmod : n % 2 = 1 := by
      have hlt := Nat.mod_lt n (by decide : 0 < 2)
      omega
    have hform : n = 1 + 2 * (n / 2) := by
      have hdivision := Nat.mod_add_div n 2
      omega
    rw [hform, step_one_add_two_mul]
    omega

theorem step_shift_eq_of_odd (n : Nat) (h : n % 2 ≠ 0) :
    2 * (step n + 1) = 3 * (n + 1) := by
  have hmod : n % 2 = 1 := by
    have hlt := Nat.mod_lt n (by decide : 0 < 2)
    omega
  have hform : n = 1 + 2 * (n / 2) := by
    have hdivision := Nat.mod_add_div n 2
    omega
  rw [hform, step_one_add_two_mul]
  omega

theorem step_shift_eq_of_even (n : Nat) (h : n % 2 = 0) :
    2 * (step n + 1) = n + 2 := by
  obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  rw [step_two_mul]
  omega

/-- On an odd branch, shifting by two gives the slightly sharper exact
identity used once a later even branch is known. -/
theorem step_shift_two_eq_of_odd (n : Nat) (h : n % 2 ≠ 0) :
    2 * (step n + 2) = 3 * n + 5 := by
  have hshift := step_shift_eq_of_odd n h
  omega

/-- Iterating the one-step shifted bound. -/
theorem shifted_iterate_bound (n t : Nat) :
    2 ^ t * (iterate n t + 1) ≤ 3 ^ t * (n + 1) := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
      calc
        2 ^ (t + 1) * (iterate n (t + 1) + 1) =
            2 * (2 ^ t * (iterate (step n) t + 1)) := by
              rw [iterate_succ, Nat.pow_succ]
              ac_rfl
        _ ≤ 2 * (3 ^ t * (step n + 1)) :=
          Nat.mul_le_mul_left 2 (ih (step n))
        _ = 3 ^ t * (2 * (step n + 1)) := by ac_rfl
        _ ≤ 3 ^ t * (3 * (n + 1)) :=
          Nat.mul_le_mul_left _ (step_shift_le n)
        _ = 3 ^ (t + 1) * (n + 1) := by
          rw [Nat.pow_succ]
          ac_rfl

/-- If all of the first `t` branches are odd, the general shifted bound is
an equality. -/
theorem shifted_iterate_eq_of_all_odd (n t : Nat)
    (hall : oddCount n t = t) :
    2 ^ t * (iterate n t + 1) = 3 ^ t * (n + 1) := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
      by_cases h : n % 2 = 0
      · rw [oddCount_succ] at hall
        simp only [h, if_pos, Nat.zero_add] at hall
        have hle := oddCount_le_steps (step n) t
        omega
      · rw [oddCount_succ] at hall
        simp only [h, if_false] at hall
        have hsuffix : oddCount (step n) t = t := by omega
        calc
          2 ^ (t + 1) * (iterate n (t + 1) + 1) =
              2 * (2 ^ t * (iterate (step n) t + 1)) := by
                rw [iterate_succ, Nat.pow_succ]
                ac_rfl
          _ = 2 * (3 ^ t * (step n + 1)) := by rw [ih (step n) hsuffix]
          _ = 3 ^ t * (2 * (step n + 1)) := by ac_rfl
          _ = 3 ^ t * (3 * (n + 1)) := by rw [step_shift_eq_of_odd n h]
          _ = 3 ^ (t + 1) * (n + 1) := by
            rw [Nat.pow_succ]
            ac_rfl

/-- An all-odd prefix of length `t` forces the shifted input into the unique
residue class `0` modulo `2^t`. -/
theorem pow_two_dvd_succ_of_all_odd (n t : Nat)
    (hall : oddCount n t = t) : 2 ^ t ∣ n + 1 := by
  have hexact := shifted_iterate_eq_of_all_odd n t hall
  have hd : 2 ^ t ∣ 3 ^ t * (n + 1) := by
    rw [← hexact]
    exact ⟨iterate n t + 1, by ac_rfl⟩
  have hcoprime : Nat.Coprime (2 ^ t) (3 ^ t) :=
    Nat.Coprime.pow t t (by decide)
  exact hcoprime.dvd_of_dvd_mul_left hd

/-- Once at least one even branch occurs, one factor of three is absent
from the worst-case shifted growth estimate. -/
theorem strengthened_shifted_bound_of_even_branch (n t : Nat)
    (hfew : oddCount n t < t) :
    2 ^ t * (iterate n t + 1) ≤ 3 ^ (t - 1) * (n + 2) := by
  induction t generalizing n with
  | zero => simp at hfew
  | succ t ih =>
      by_cases h : n % 2 = 0
      · calc
          2 ^ (t + 1) * (iterate n (t + 1) + 1) =
              2 * (2 ^ t * (iterate (step n) t + 1)) := by
                rw [iterate_succ, Nat.pow_succ]
                ac_rfl
          _ ≤ 2 * (3 ^ t * (step n + 1)) :=
            Nat.mul_le_mul_left 2 (shifted_iterate_bound (step n) t)
          _ = 3 ^ t * (2 * (step n + 1)) := by ac_rfl
          _ = 3 ^ t * (n + 2) := by rw [step_shift_eq_of_even n h]
          _ = 3 ^ ((t + 1) - 1) * (n + 2) := by simp
      · have hsuffix : oddCount (step n) t < t := by
          rw [oddCount_succ] at hfew
          simp only [h, if_false] at hfew
          omega
        have ht : 0 < t := by
          have hnonneg := Nat.zero_le (oddCount (step n) t)
          omega
        have hpow : 3 ^ t = 3 ^ (t - 1) * 3 := by
          calc
            3 ^ t = 3 ^ ((t - 1) + 1) := by congr 1 <;> omega
            _ = 3 ^ (t - 1) * 3 := by rw [Nat.pow_succ]
        calc
          2 ^ (t + 1) * (iterate n (t + 1) + 1) =
              2 * (2 ^ t * (iterate (step n) t + 1)) := by
                rw [iterate_succ, Nat.pow_succ]
                ac_rfl
          _ ≤ 2 * (3 ^ (t - 1) * (step n + 2)) :=
            Nat.mul_le_mul_left 2 (ih (step n) hsuffix)
          _ = 3 ^ (t - 1) * (2 * (step n + 2)) := by ac_rfl
          _ = 3 ^ (t - 1) * (3 * n + 5) := by
            rw [step_shift_two_eq_of_odd n h]
          _ ≤ 3 ^ (t - 1) * (3 * (n + 2)) := by
            apply Nat.mul_le_mul_left
            omega
          _ = 3 ^ t * (n + 2) := by rw [hpow]; ac_rfl
          _ = 3 ^ ((t + 1) - 1) * (n + 2) := by simp

/-- Every input strictly below `2^r-1` has an even branch among its first
`r+2` branches. -/
theorem smaller_mersenne_has_even_branch (n r : Nat)
    (hn : n < 2 ^ r - 1) : oddCount n (r + 2) < r + 2 := by
  have hle := oddCount_le_steps n (r + 2)
  by_cases hall : oddCount n (r + 2) = r + 2
  · have hd := pow_two_dvd_succ_of_all_odd n (r + 2) hall
    have hshiftPos : 0 < n + 1 := by omega
    have hdivLower : 2 ^ (r + 2) ≤ n + 1 := Nat.le_of_dvd hshiftPos hd
    have hrpowPos : 0 < 2 ^ r := Nat.pow_pos (by decide)
    have hpowers : 2 ^ r < 2 ^ (r + 2) := by
      rw [Nat.pow_add]
      simp [Nat.pow_succ]
      omega
    omega
  · omega

/-- Exact shifted value at the second step beyond the odd run. -/
theorem odd_mersenne_second_cliff_scaled (t : Nat) :
    let r := 2 * t + 1
    let M := 2 ^ r - 1
    4 * (iterate M (r + 2) + 1) = 3 ^ (r + 1) + 3 := by
  dsimp only
  obtain ⟨d, hfactor, hodd⟩ := odd_three_pow_sub_one_factor t
  have hrun : iterate (2 ^ (2 * t + 1) - 1) (2 * t + 1 + 1) = d := by
    simpa using iterate_odd_then_even_of_factor 1 (2 * t + 1) 1 d
      (by decide) (by simpa using hfactor)
  have hdecomp : 2 * t + 1 + 2 = (2 * t + 1 + 1) + 1 := by omega
  have hnext : iterate (2 ^ (2 * t + 1) - 1) (2 * t + 1 + 2) = step d := by
    rw [hdecomp, iterate_add_steps, hrun]
    rfl
  have hdshift : 2 * (d + 1) = 3 ^ (2 * t + 1) + 1 := by
    have hpos : 0 < 3 ^ (2 * t + 1) := Nat.pow_pos (by decide)
    omega
  have hoddne : d % 2 ≠ 0 := by omega
  have hstep := step_shift_eq_of_odd d hoddne
  rw [hnext]
  rw [Nat.pow_succ]
  omega

/-- For odd `r`, the Mersenne input `2^r-1` strictly dominates every
smaller input after exactly `r+2` accelerated Collatz steps. -/
theorem odd_mersenne_strictly_largest_after_two_more (r n : Nat)
    (hrodd : r % 2 = 1) (hn : n < 2 ^ r - 1) :
    iterate n (r + 2) < iterate (2 ^ r - 1) (r + 2) := by
  let t := r / 2
  have hrEq : r = 2 * t + 1 := by
    dsimp [t]
    have hdivision := Nat.mod_add_div r 2
    omega
  have hfew := smaller_mersenne_has_even_branch n r hn
  have hbound := strengthened_shifted_bound_of_even_branch n (r + 2) hfew
  have hnTop : n + 2 ≤ 2 ^ r := by omega
  have hscaled :
      2 ^ (r + 2) * (iterate n (r + 2) + 1) ≤ 3 ^ (r + 1) * 2 ^ r := by
    exact Nat.le_trans hbound (Nat.mul_le_mul_left _ hnTop)
  have hrpowPos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  have hcancel : 4 * (iterate n (r + 2) + 1) ≤ 3 ^ (r + 1) := by
    have hpow : 2 ^ (r + 2) = 2 ^ r * 4 := by
      rw [Nat.pow_add]
    rw [hpow] at hscaled
    have hreorder : 2 ^ r * 4 * (iterate n (r + 2) + 1) =
        2 ^ r * (4 * (iterate n (r + 2) + 1)) := by ac_rfl
    rw [hreorder] at hscaled
    have hrhs : 3 ^ (r + 1) * 2 ^ r = 2 ^ r * 3 ^ (r + 1) := by ac_rfl
    rw [hrhs] at hscaled
    exact Nat.le_of_mul_le_mul_left hscaled hrpowPos
  have hm := odd_mersenne_second_cliff_scaled t
  dsimp only at hm
  rw [← hrEq] at hm
  have hfour :
      4 * (iterate n (r + 2) + 1) <
        4 * (iterate (2 ^ r - 1) (r + 2) + 1) := by
    rw [hm]
    omega
  have hshift : iterate n (r + 2) + 1 <
      iterate (2 ^ r - 1) (r + 2) + 1 := Nat.lt_of_mul_lt_mul_left hfour
  omega

private theorem shifted_step_lower (n : Nat) : n + 1 ≤ 2 * (step n + 1) := by
  by_cases h : n % 2 = 0
  · rw [step_shift_eq_of_even n h]
    omega
  · rw [step_shift_eq_of_odd n h]
    omega

private theorem shifted_iterate_lower (n t : Nat) :
    n + 1 ≤ 2 ^ t * (iterate n t + 1) := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
      rw [iterate_succ, Nat.pow_succ]
      calc
        n + 1 ≤ 2 * (step n + 1) := shifted_step_lower n
        _ ≤ 2 * (2 ^ t * (iterate (step n) t + 1)) :=
          Nat.mul_le_mul_left _ (ih (step n))
        _ = (2 ^ t * 2) * (iterate (step n) t + 1) := by ac_rfl

private theorem shifted_iterate_bound_by_counts (n t : Nat) (positive : 0 < n) :
    let s := oddCount n t
    let e := t - s
    2 ^ s * 3 ^ e * (iterate n t + 1) ≤ 3 ^ s * 2 ^ e * (n + 1) := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
      dsimp only
      rw [iterate_succ, oddCount_succ]
      let s := oddCount (step n) t
      let e := t - s
      have count : s ≤ t := oddCount_le_steps (step n) t
      by_cases h : n % 2 = 0
      · simp only [h, if_pos, Nat.zero_add]
        have he := step_shift_eq_of_even n h
        have stepPositive : 0 < step n := by omega
        have budget : t + 1 - s = e + 1 := by dsimp [e]; omega
        change 2 ^ s * 3 ^ (t + 1 - s) * _ ≤ 3 ^ s * 2 ^ (t + 1 - s) * _
        rw [budget, Nat.pow_succ, Nat.pow_succ]
        have evenFactor : 3 * (step n + 1) ≤ 2 * (n + 1) := by omega
        calc
          _ = 3 * (2 ^ s * 3 ^ e * (iterate (step n) t + 1)) := by ac_rfl
          _ ≤ 3 * (3 ^ s * 2 ^ e * (step n + 1)) :=
            Nat.mul_le_mul_left 3 (ih (step n) stepPositive)
          _ = (3 ^ s * 2 ^ e) * (3 * (step n + 1)) := by ac_rfl
          _ ≤ (3 ^ s * 2 ^ e) * (2 * (n + 1)) := Nat.mul_le_mul_left _ evenFactor
          _ = _ := by ac_rfl
      · simp only [h, if_false]
        have ho := step_shift_eq_of_odd n h
        have stepPositive : 0 < step n := by omega
        have budget : t + 1 - (1 + s) = e := by dsimp [e]; omega
        change 2 ^ (1 + s) * 3 ^ (t + 1 - (1 + s)) * _ ≤
          3 ^ (1 + s) * 2 ^ (t + 1 - (1 + s)) * _
        rw [budget, Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.pow_one]
        calc
          _ = 2 * (2 ^ s * 3 ^ e * (iterate (step n) t + 1)) := by ac_rfl
          _ ≤ 2 * (3 ^ s * 2 ^ e * (step n + 1)) :=
            Nat.mul_le_mul_left 2 (ih (step n) stepPositive)
          _ = (3 ^ s * 2 ^ e) * (2 * (step n + 1)) := by ac_rfl
          _ = _ := by rw [ho]; ac_rfl

/-- A smaller positive start that merges `t` steps beyond the Mersenne peak
needs more than `r - 2*t` excess odd steps over even steps. -/
theorem smaller_join_requires_odd_steps (r n t u : Nat) (positive : 0 < n)
    (smaller : n < 2 ^ r - 1)
    (join : iterate (2 ^ r - 1) (r + t) = iterate n u) :
    r + (u - oddCount n u) < oddCount n u + 2 * t := by
  rw [iterate_add_steps] at join
  have peak : iterate (2 ^ r - 1) r = 3 ^ r - 1 := by
    simpa using iterate_two_pow_mul_sub_one 1 r (by decide)
  rw [peak] at join
  let s := oddCount n u
  let e := u - s
  apply Nat.lt_of_not_ge
  intro insufficient
  change s + 2 * t ≤ r + e at insufficient
  let k := r + e - (s + 2 * t)
  have exponent : r + e = s + 2 * t + k := by dsimp [k]; omega
  have scale : 2 ^ (t + 2 * t + k) ≤ 3 ^ (2 * t + k) := by
    rw [show t + 2 * t + k = 3 * t + k by omega, Nat.pow_add, Nat.pow_add,
      Nat.pow_mul, Nat.pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2 ^ 3 ≤ 3 ^ 2) t)
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k)
  have upperScale : 2 ^ t * (3 ^ s * 2 ^ e * 2 ^ r) ≤ 2 ^ s * 3 ^ e * 3 ^ r := calc
    _ = 3 ^ s * (2 ^ t * 2 ^ (r + e)) := by rw [Nat.pow_add]; ac_rfl
    _ = (2 ^ s * 3 ^ s) * 2 ^ (t + 2 * t + k) := by
      rw [exponent, Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_add]
      ac_rfl
    _ ≤ (2 ^ s * 3 ^ s) * 3 ^ (2 * t + k) := Nat.mul_le_mul_left _ scale
    _ = 2 ^ s * (3 ^ s * 3 ^ (2 * t + k)) := by ac_rfl
    _ = _ := by
      rw [← Nat.pow_add, ← Nat.add_assoc, ← exponent, Nat.pow_add]
      ac_rfl
  have lower := shifted_iterate_lower (3 ^ r - 1) t
  have cancel : 3 ^ r - 1 + 1 = 3 ^ r := by
    have pos : 0 < (3 : Nat) ^ r := Nat.pow_pos (by decide)
    omega
  rw [cancel, join] at lower
  have upper : 2 ^ s * 3 ^ e * (iterate n u + 1) ≤ 3 ^ s * 2 ^ e * (n + 1) :=
    shifted_iterate_bound_by_counts n u positive
  have strict : n + 1 < 2 ^ r := by omega
  have impossible : 2 ^ s * 3 ^ e * 3 ^ r < 2 ^ s * 3 ^ e * 3 ^ r := calc
    _ ≤ (2 ^ s * 3 ^ e) * (2 ^ t * (iterate n u + 1)) := Nat.mul_le_mul_left _ lower
    _ = 2 ^ t * (2 ^ s * 3 ^ e * (iterate n u + 1)) := by ac_rfl
    _ ≤ 2 ^ t * (3 ^ s * 2 ^ e * (n + 1)) := Nat.mul_le_mul_left _ upper
    _ < 2 ^ t * (3 ^ s * 2 ^ e * 2 ^ r) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left strict
        (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))
        (Nat.pow_pos (by decide))
    _ ≤ _ := upperScale
  exact (Nat.lt_irrefl _ impossible)

/-- The even-odd pair at an odd Mersenne crest exposes the factorization
of `3^(r+1)-1`. Stripping the remaining powers of two reaches its quotient. -/
theorem normalized_odd_mersenne (r N q : Nat) (odd : r % 2 = 1)
    (factor : 3 ^ (r + 1) - 1 = 2 ^ (N + 2) * q) :
    iterate (2 ^ r - 1) (r + 2 + N) = q := by
  let t := r / 2
  have hr : r = 2 * t + 1 := by
    dsimp [t]
    have division := Nat.mod_add_div r 2
    omega
  obtain ⟨d, hd, hdodd⟩ := odd_three_pow_sub_one_factor t
  rw [← hr] at hd
  have first : iterate (2 ^ r - 1) (r + 1) = d := by
    simpa using iterate_odd_then_even_of_factor 1 r 1 d (by decide) (by simpa using hd)
  have affine := step_shift_eq_of_odd d (by omega)
  have scaled : 4 * step d = 3 ^ (r + 1) - 1 := by
    rw [Nat.pow_succ]
    omega
  have remaining : step d = 2 ^ N * q := by
    rw [Nat.pow_add 2 N 2, show 2 ^ 2 = 4 by decide] at factor
    rw [show 2 ^ N * 4 * q = 4 * (2 ^ N * q) by ac_rfl] at factor
    omega
  rw [show r + 2 + N = (r + 1) + (1 + N) by omega, iterate_add_steps, first,
    iterate_add_steps, show iterate d 1 = step d by rfl, remaining, iterate_two_pow_mul]

end CollatzMersenneObstacle
