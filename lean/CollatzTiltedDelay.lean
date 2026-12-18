import CollatzTiltedRecord
import CollatzTiltedSparse

/-!
# What can be forced inside each parameter interval

There is a long strictly positive prefix somewhere in every dyadic block,
even though only a vanishing fraction can miss the full-width test.
The last theorem excludes the third post-crest clock as the final tilted
record when the parameter has sparse low digits.
-/

namespace CollatzTiltedDelay

open CollatzDescent CollatzRunDescent CollatzTiltedFamily
open CollatzTiltedRecord CollatzTiltedDensity CollatzTiltedSparse

/-- In every block of 2^t consecutive k, one seed begins with t+2 odd inputs. -/
theorem all_odd_in_block (a t : Nat) :
    ∃ k, a ≤ k ∧ k < a+2^t ∧ oddCount (seed k) (t+2) = t+2 := by
  induction t with
  | zero =>
    have h := seed_mod_four a
    have h1 : seed a % 2 ≠ 0 := by omega
    have h2 : step (seed a) % 2 ≠ 0 := by rw [step, if_neg h1]; omega
    refine ⟨a, Nat.le_refl a, by simp, ?_⟩
    simp [oddCount, h1, h2]
  | succ t ih =>
    obtain ⟨k, lo, hi, count⟩ := ih
    rw [Nat.pow_succ 2 t, show t+1+2 = t+2+1 by omega]
    by_cases even : iterate (seed k) (t+2) % 2 = 0
    · obtain ⟨q, lift⟩ := seed_lift k t
      have next : iterate (seed (k+2^t)) (t+2) % 2 ≠ 0 := by
        rw [lift, iterate_add_pow_mul, Nat.add_mod, even, Nat.mul_mod, Nat.pow_mod,
            show 3%2=1 by decide, Nat.one_pow]
        omega
      have same : oddCount (seed (k+2^t)) (t+2) = t+2 := by
        rw [lift, oddCount_add_pow_mul, count]
      refine ⟨k+2^t, by omega, by omega, ?_⟩
      rw [oddCount_add_steps _ (t+2) 1, same]
      rw [oddCount_succ _ 0, if_neg next, oddCount_zero, Nat.add_zero]
    · refine ⟨k, lo, by omega, ?_⟩
      rw [oddCount_add_steps _ (t+2) 1, count]
      rw [oddCount_succ _ 0, if_neg even, oddCount_zero, Nat.add_zero]

/-- Even a continuation of all evens cannot force a return before
ceil(13*(t+2)/7). The quantifiers here are uniform in the interval start. -/
theorem forced_delay (a t : Nat) :
    ∃ k, a ≤ k ∧ k < a+2^t ∧
      ∀ j, 0 < j → 7*j < 13*(t+2) → 7*j < 13*oddCount (seed k) j := by
  obtain ⟨k, lo, hi, count⟩ := all_odd_in_block a t
  refine ⟨k, lo, hi, ?_⟩
  intro j pos early
  by_cases short : j ≤ t+2
  · obtain ⟨d, eq⟩ := Nat.exists_eq_add_of_le short
    have split := oddCount_add_steps (seed k) j d
    rw [← eq, count] at split
    have := oddCount_le (iterate (seed k) j) d
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge short)
    rw [oddCount_add_steps, count]
    omega

/-- When the family test succeeds, the strict surplus required at clock
three in the full-width reduction is impossible. -/
theorem exclude_third (k : Nat) (ok : Returns k) :
    ¬ (∀ j, 0 < j → j ≤ (iterate (3^(8*k+5)-1) 3).log2+1 →
      7*j < 13*oddCount (iterate (3^(8*k+5)-1) 3) j) := by
  have crest := (crest_three (8*k+5) (by omega)).2.2.1
  rw [crest, ← seed_eq_X]
  obtain ⟨j, pos, le, good⟩ := ok
  exact fun strict => Nat.not_lt_of_ge good (strict j pos le)

/-- On the certified family, a missed Mersenne descent forces a later
restart. The 13s−7t scores at times 0,1,2,3 are 0,−7,−1,−8. -/
theorem later_restart (k : Nat) (large : 2 ≤ k) (sparse : Sparse k)
    (stays : ∀ i ≤ 5*(8*k+5), 2^(8*k+5)-1 ≤ iterate (3^(8*k+5)-1) i) :
    let r := 8*k+5
    ∃ t, 7 ≤ t ∧ t < 4*r ∧ TiltedRecord (3^r-1) t ∧
      ∀ j, 0 < j → j ≤ (iterate (3^r-1) t).log2 + 1 →
        7*j < 13*oddCount (iterate (3^r-1) t) j := by
  let r := 8*k+5
  let n := 3^r-1
  obtain ⟨t, m, x, w, start, early, _, _, state, isOdd, _, width, long, _, surplus, record⟩ :=
    tilted_reduction r (by dsimp [r]; omega) stays
  rw [width, state] at surplus
  have notThree : t ≠ 3 := by
    intro e
    rw [e] at surplus
    exact exclude_third k (sparse_returns k sparse large) surplus
  have first := crest_three r (by dsimp [r]; omega)
  have count3 : oddCount n 3 = 1 := first.2.2.2.1
  rw [width, state] at long
  have late : 3 < t := by
    by_cases early2 : t = 2
    · have even : 3^(r+1)%8 = 1 := by
        rw [show r+1 = 2*(4*k+3) by dsimp [r]; omega, Nat.pow_mul, Nat.pow_mod,
            show (3:Nat)^2%8 = 1 by decide, Nat.one_pow]
      rw [state, early2, first.2.1] at isOdd
      omega
    by_cases early1 : t = 1
    · have enough : 2 ≤ (iterate n t).log2+1 := Nat.le_trans (by dsimp [r]; omega) long
      have h := surplus 2 (by decide) enough
      have split := oddCount_add_steps n 1 2
      rw [show 1+2 = 3 by decide, count3] at split
      change 7*2 < 13*oddCount (iterate n t) 2 at h
      rw [early1] at h
      omega
    omega
  have two : oddCount (iterate n 3) 2 = 2 := by
    have bits : iterate n 3 % 4 = 3 := first.2.2.1.symm ▸ first.2.2.2.2
    have odd1 : iterate n 3 % 2 ≠ 0 := by omega
    have odd2 : step (iterate n 3) % 2 ≠ 0 := by rw [step, if_neg odd1]; omega
    rw [oddCount_succ _ 1, if_neg odd1, oddCount_succ _ 0, if_neg odd2, oddCount_zero]
  have cmp := record 3 (by omega)
  change 13 * oddCount n t + 7*3 ≤ 13 * oddCount n 3 + 7*t at cmp
  have minSeven : 7 ≤ t := by
    by_cases four : t = 4
    · have split := oddCount_add_steps n 3 1
      have h := oddCount_add_steps (iterate n 3) 1 1
      have := oddCount_le (iterate (iterate n 3) 1) 1
      rw [show 1+1 = 2 by decide, two] at h
      rw [four, show 4 = 3+1 by decide] at cmp
      omega
    obtain ⟨d, eq⟩ : ∃ d, t = 3+2+d := ⟨t-5, by omega⟩
    rw [eq, oddCount_add_steps n (3+2) d, oddCount_add_steps n 3 2, two] at cmp
    omega
  exact ⟨t, minSeven, early, record, surplus⟩

end CollatzTiltedDelay
