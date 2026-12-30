import D28Clocks
import D29Routes

/-! Apply the two bounds to Claude's invariant and to every nontrivial
Positive clock, using the modulus restriction from D2.8. -/

namespace D29Meaning
open SmallMachineSlow OELRoutes

variable {n : Nat}

/-- An invariant is preserved as far as the last positive input. -/
theorem lastLabel (r : Reader n) (step : ∀ x, 2 < x → r.label (tick 14031 x) = r.label x)
    {x t e : Nat} (via : Via x t e) : r.label x = r.label e := by
  have same (i : Nat) (hi : i < t) :
      r.label x = r.label (run 14031 x i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have next := via.2.2.2 _ hi
      have pos := via.2.2.2 i (by omega)
      rw [run] at next ⊢
      have large : 2 < run 14031 x i := by
        rcases show run 14031 x i = 1 ∨ run 14031 x i = 2 ∨ 2 < run 14031 x i
          by omega with h | h | h
        · rw [h, show tick 14031 1 = 0 by decide +kernel] at next
          omega
        · rw [h, show tick 14031 2 = 0 by decide +kernel] at next
          omega
        · exact h
      exact (ih (by omega)).trans (step _ large).symm
  rw [← via.2.2.1]
  exact same _ (Nat.sub_lt via.1 (by decide))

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
  have small := Nat.le_of_dvd (by decide : 0 < 3) dvd
  have eq : g = 3 := by
    rcases show g = 2 ∨ g = 3 by omega with h | h
    · subst g
      exact False.elim (by revert dvd; decide)
    · exact h
  subst g
  exact ⟨rfl, D29Routes.Phases.lowerBound r law⟩

end D29Meaning
