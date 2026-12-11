import CollatzOrderBounds

/-!
# Exact rational recurrence orders for a five-bit seed

A finite computation checks first entrance only. The recurrence orders
at all later horizons follow from the general first-entry theorem.
-/

namespace CollatzOrderExamples

open CollatzHankelGrowth CollatzRepeatOrder CollatzOrderJump

private theorem entry_of_run (g : Bool) (x t : Nat) (ends : state g x t = 2)
    (prior : ∀ i : Fin t, 2 < state g x i.val) : FirstEntry g x t := by
  refine ⟨.inr ends, fun k hk early => ?_⟩
  have high : 2 < state g x k := prior ⟨k,hk⟩
  unfold InCycle at early
  omega

set_option maxRecDepth 8000 in
theorem ordinary_27 (n : Nat) (long : 141 ≤ n) :
    Least (forcing false 27) 71 n := by
  have ent := entry_of_run false 27 69 (by decide) (by decide)
  exact entry_exact false 27 69 n ent long

set_option maxRecDepth 8000 in
theorem neighbor_27 (n : Nat) (long : 97 ≤ n) :
    Least (forcing true 27) 49 n := by
  have ent := entry_of_run true 27 47 (by decide) (by decide)
  exact entry_exact true 27 47 n ent long

end CollatzOrderExamples
