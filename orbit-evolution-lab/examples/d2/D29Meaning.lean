import D28Clocks
import D29Routes

/-! Apply the two bounds to Claude's invariant and to every nontrivial
Positive clock, using the modulus restriction from D2.8. -/

namespace D29Meaning
open SmallMachineSlow OELRoutes

variable {n : Nat}

/-- An invariant is preserved as far as the last positive input. -/
theorem lastLabel (r : Reader n) (step : ∀ x, 2 < x → r.label (tick 14031 x) = r.label x)
    {x t e : Nat} (via : Via x t e) : r.label x = r.label e :=
  OELRoutes.lastLabel r step via

theorem invariant (r : Reader n) (exits : r.label 1 ≠ r.label 2)
    (step : ∀ x, 2 < x → r.label (tick 14031 x) = r.label x) :
    84 ≤ n := by
  apply D29Routes.Routes.lowerBound r
  intro x t y u hx hy
  rw [lastLabel r step hx, lastLabel r step hy]
  exact exits

theorem positiveClock (r : Reader n) (g : Nat) (hg : 2 ≤ g)
    (law : ∀ x, 0 < x → r.label (tick 14031 x) = (r.label x + 1) % g) :
    g = 3 ∧ 99 ≤ n := by
  have dvd := Clock14031Positive.modulus r.label g hg law
  have eq := modulus_three hg dvd
  subst g
  exact ⟨rfl, D29Routes.Phases.lowerBound r law⟩

end D29Meaning
