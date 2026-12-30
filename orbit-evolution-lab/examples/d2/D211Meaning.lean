import D28Clocks
import D211Gaps

/-! The state counts concern deterministic readers of ordinary binary inputs
from low to high. Each conclusion holds even if some orbits never reach zero. -/

namespace D211Meaning
open SmallMachineSlow OELRoutes OELRouteGaps

variable {n : Nat}

/-- Every window along the zero transition needs 401 distinct states. -/
theorem window (r : Reader n) (law : Separates r ∨ Clock r) (start : Nat) :
    ((List.range 401).map (fun i => state r (start+i))).Nodup :=
  distinct D211Gaps.verified r law start

/-- Separate first entrances via 1 from first entrances via 2. -/
theorem route (r : Reader n) (law : Separates r) : 401 ≤ n :=
  lowerBound D211Gaps.verified r (Or.inl law)

/-- In particular, an invariant above the two exits must pay the same cost. -/
theorem invariant (r : Reader n) (exits : r.label 1 ≠ r.label 2)
    (step : ∀ x, 2 < x → r.label (tick 14031 x) = r.label x) :
    401 ≤ n := by
  apply route r
  intro x t y u hx hy
  rw [lastLabel r step hx, lastLabel r step hy]
  exact exits

/-- The three-cycle fixes the only possible nontrivial modulus.
The phase comparisons then give the separate state bound. -/
theorem positiveClock (r : Reader n) (g : Nat) (hg : 2 ≤ g)
    (law : ∀ x, 0 < x → r.label (tick 14031 x) = (r.label x + 1) % g) :
    g = 3 ∧ 401 ≤ n := by
  have eq := modulus_three hg (Clock14031Positive.modulus r.label g hg law)
  subst g
  exact ⟨rfl, lowerBound D211Gaps.verified r (Or.inr law)⟩

end D211Meaning
