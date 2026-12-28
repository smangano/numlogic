import OELGrouping

/-!
# Why the first historical exclusion needs a starting-width guard

This concrete computation uses the example in section 3 of 1494-speed.md.
No SAT claim or width threshold is assumed here.
-/

namespace Audit1494
open SmallMachineSlow (run)
open SmallMachineRegular (width)
open OELGrouping

def first : List Int := (List.replicate 10 [-2, 1, 1, 1]).flatten

theorem witness : run 1494 0x1282ff 2 = 0x742ef3 ∧
    width 0x742ef3 = 23 ∧ trace 1494 0x742ef3 40 = first := by
  decide +kernel

/-- Every sound all-input graph in this interface has a path for record 1. -/
theorem must_admit {n : Nat} {g : Graph n} {v : Nat → Fin n} (h : Tracks 1494 g v) :
    g.starts first ≠ [] := by
  intro empty
  exact h.excludes empty _ _ witness.2.2

#print axioms witness
#print axioms must_admit
end Audit1494
