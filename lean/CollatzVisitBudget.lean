import CollatzParityExclusion
import CollatzMersenneOddBudget

/-!
# A return test using only simultaneous true low bits

The visit count at times 0 through 43*k-1 includes the pair spanning
the final tick. A budget of 11*k tolerates slightly more than one visit
in four. All clocks count shortcuts.
-/

namespace CollatzVisitBudget

open CollatzDescent CollatzRunDescent CollatzParityExclusion CollatzMersenneOddBudget

private theorem ratio {k s : Nat} (pos : 0 < k) (bound : s ≤ 27*k) :
    190^s < 2^(43*k) * 63^s := by
  obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le bound
  apply Nat.lt_of_mul_lt_mul_right (a := 63^d)
  calc
    _ ≤ 190^s * 190^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) d)
    _ = 190^(27*k) := by rw [← Nat.pow_add, ← eq]
    _ < 2^(43*k) * 63^(27*k) := by
      rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
      exact Nat.pow_lt_pow_left (by decide) (by omega)
    _ = _ := by rw [Nat.mul_assoc, ← Nat.pow_add, ← eq]

-- Only 27, 31 and 47 in this bank need more than 43 ticks.
private def dropped (x t : Nat) : Bool :=
  (List.range (t+1)).any fun j => decide (iterate x j < x)

private theorem small : ∀ x : Fin 63, 1 < x.val →
    dropped x.val 59 = true ∧
    (dropped x.val 43 = true ∨ 11 < visitsModFour 3 x.val 43) := by
  decide

private theorem of_dropped {x t : Nat} (h : dropped x t = true) :
    ∃ j, 0 < j ∧ j ≤ t ∧ iterate x j < x := by
  obtain ⟨j,hj,lt⟩ := List.any_eq_true.mp h
  have := List.mem_range.mp hj
  have down := of_decide_eq_true lt
  exact ⟨j,Nat.pos_of_ne_zero (by intro eq; subst j; simp at down),by omega,down⟩

/-- One qualifying prefix guarantees a strict drop, even if it includes
a long initial rise. The endpoint itself need not be the first drop. -/
theorem drop_of_visits {x k : Nat} (start : 1 < x) (pos : 0 < k)
    (few : visitsModFour 3 x (43*k) ≤ 11*k) :
    ∃ j, 0 < j ∧ j ≤ 43*k ∧ iterate x j < x := by
  by_cases big : 63 ≤ x
  · apply Classical.byContradiction
    intro fail
    have above (i : Nat) (hi : i ≤ 43*k) : x ≤ iterate x i := by
      by_cases zero : i = 0
      · simp [zero]
      · exact Nat.le_of_not_gt (fun lt => fail ⟨i,by omega,hi,lt⟩)
    have count := odd_count_le_visits_three x (43*k)
    have bound := iterate_bound_above_63 x (43*k)
      (fun i hi => Nat.le_trans big (above i (by omega)))
    have strict := ratio (s := oddCount x (43*k)) pos (by omega)
    have end_ge := above _ (Nat.le_refl _)
    exact (Nat.not_lt_of_ge bound) (Nat.mul_lt_mul_of_lt_of_le strict end_ge (by omega))
  · obtain ⟨late,early⟩ := small ⟨x,by omega⟩ start
    by_cases first : k = 1
    · subst k
      exact of_dropped (early.resolve_right (Nat.not_lt_of_ge few))
    · obtain ⟨j,hj,le,lt⟩ := of_dropped late
      exact ⟨j,hj,by omega,lt⟩

private theorem live (n i : Nat) (h : 0 < n) : 0 < iterate n i := by
  induction i generalizing n with
  | zero => exact h
  | succ i ih =>
    apply ih (step n)
    unfold step
    split <;> omega

/-- This sharpens the previous 1/5 visit obstruction for a least failure. -/
theorem least_visits {x k : Nat} (least : CollatzMergerSignature.LeastNonconverger x)
    (pos : 0 < k) : 11*k < visitsModFour 3 x (43*k) := by
  have start : 1 < x := by
    have := least.positive
    have ne : x ≠ 1 := least.avoids_one 0
    omega
  apply Nat.lt_of_not_ge
  intro few
  obtain ⟨j,_,_,down⟩ := drop_of_visits start pos few
  obtain ⟨t,hit⟩ := least.smaller _ (live x j least.positive) down
  exact least.avoids_one (j+t) ((iterate_add_steps x j t).trans hit)

private theorem visits_add (x t u : Nat) :
    visitsModFour 3 x (t+u) =
    visitsModFour 3 x t + visitsModFour 3 (iterate x t) u := by
  induction t generalizing x with
  | zero => simp [visitsModFour]
  | succ t ih =>
    rw [Nat.succ_add, visitsModFour, visitsModFour, iterate_succ, ih, Nat.add_assoc]

private theorem cycle (t : Nat) : visitsModFour 3 1 t = 0 := by
  match t with
  | 0 => rfl
  | 1 => rfl
  | t+2 =>
    rw [Nat.add_comm t 2, visits_add, show iterate 1 2 = 1 by decide,
      show visitsModFour 3 1 2 = 0 by decide, cycle t]

/-- A deadline is unnecessary. A separate qualifying prefix for each
input is exactly equivalent to universal arrival at the trivial cycle. -/
theorem visits_iff_collatz :
    (∀ x : Nat, 1 < x → ∃ k, 0 < k ∧ visitsModFour 3 x (43*k) ≤ 11*k) ↔
    (∀ x : Nat, 0 < x → ∃ t, iterate x t = 1) := by
  constructor
  · intro test x pos
    induction x using Nat.strongRecOn with
    | ind x ih =>
      by_cases one : x = 1
      · exact ⟨0,one⟩
      obtain ⟨k,hk,few⟩ := test x (by omega)
      obtain ⟨j,_,_,down⟩ := drop_of_visits (by omega) hk few
      obtain ⟨t,hit⟩ := ih _ down (live x j pos)
      exact ⟨j+t,(iterate_add_steps x j t).trans hit⟩
  · intro all x hx
    obtain ⟨t,hit⟩ := all x (by omega)
    let k := t + visitsModFour 3 x t + 1
    refine ⟨k, by unfold k; omega, ?_⟩
    have enough : t ≤ 43*k := by unfold k; omega
    obtain ⟨u,eq⟩ := Nat.exists_eq_add_of_le enough
    rw [eq, visits_add, hit, cycle]
    unfold k
    omega

end CollatzVisitBudget
