import CollatzCoalescence

/-!
# A convergent orbit that re-enters 511 modulo 512 and misses the deadline there

We charge one ordinary step per shortcut plus one per odd departure.  The test
below uses the more generous allowance of 176 ordinary steps at both visits.
-/

namespace CollatzReentryWitness

open CollatzDescent CollatzRunDescent CollatzCoalescence

set_option maxRecDepth 8192

/-- A smaller example with no return to the class before 1. It takes
75 shortcuts, 40 of them odd, hence 115 ordinary steps. -/
theorem delayed_without_reentry :
    2559 % 512 = 511 ∧ iterate 2559 75 = 1 ∧ oddCount 2559 75 = 40 ∧
    (∀ t : Fin 75, iterate 2559 t ≠ 1) ∧
    (∀ t : Fin 75, iterate 2559 (t.val+1) % 512 ≠ 511) := by
  decide

/-- A bounded enumeration up to the first 1 and closure of its cycle
together describe the class visits at *all* later times. -/
theorem class_visits (t : Nat) :
    (iterate 37375 t % 512 = 511) ↔ (t = 0 ∨ t = 20) := by
  by_cases before : t < 166
  · have census : ∀ i : Fin 166,
        (iterate 37375 i.val % 512 = 511) ↔ (i.val = 0 ∨ i.val = 20) := by
      decide +kernel
    exact census ⟨t, before⟩
  · have split : t = 166 + (t-166) := by omega
    have hit : iterate 37375 166 = 1 := by decide
    have inside := cycle_closed 1 (t-166) (Or.inl rfl)
    rw [split, iterate_add_steps, hit]
    rcases inside with h | h <;> rw [h] <;> omega

private theorem first_ordinary_time (x h a : Nat)
    (first : ∀ j : Fin h, iterate x j.val ≠ 1)
    (clock : h + oddCount x h = a) (j : Nat) (hit : iterate x j = 1) :
    a ≤ j + oddCount x j := by
  have later : h ≤ j := by
    apply Nat.le_of_not_lt
    intro below
    exact first ⟨j, below⟩ hit
  have split : j = h + (j-h) := by omega
  rw [split, oddCount_add_steps]
  omega

/-- The second class visit occurs 20 shortcuts (32 ordinary steps) later. -/
theorem reentry_and_arrival :
    iterate 37375 20 = 18943 ∧ 20 + oddCount 37375 20 = 32 ∧
    iterate 37375 166 = 1 ∧ 166 + oddCount 37375 166 = 261 ∧
    iterate 18943 146 = 1 ∧ 146 + oddCount 18943 146 = 229 := by decide

/-- Every visit to the specified class misses even 176 ordinary steps to 1.
Both visited values are below 2^16, so 10.46 ln(v) < 176 at both. -/
theorem misses_every_fast_class_member (t : Nat)
    (visit : iterate 37375 t % 512 = 511) :
    iterate 37375 t < 2^16 ∧
    ∀ j, iterate (iterate 37375 t) j = 1 →
      176 < j + oddCount (iterate 37375 t) j := by
  rcases (class_visits t).mp visit with rfl | rfl
  · rw [iterate_zero]
    refine ⟨by decide, fun j hit => ?_⟩
    have bound := first_ordinary_time 37375 166 261 (by decide +kernel)
      (by decide) j hit
    omega
  · rw [reentry_and_arrival.1]
    refine ⟨by decide, fun j hit => ?_⟩
    have bound := first_ordinary_time 18943 146 229 (by decide +kernel)
      (by decide) j hit
    omega

end CollatzReentryWitness
