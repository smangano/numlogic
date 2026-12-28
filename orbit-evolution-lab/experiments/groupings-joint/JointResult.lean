import JointReaders

/-! Exact maximum cycle mean for the joint graph of the four public readers.
The search is not imported. All four group labels on a transition are
computed from one and the same integer and its actual successor. -/

namespace Joint1494
open OELGrouping
open SmallMachineSlow (tick)
open Cycles

abbrev edges (a b : Int) := Joint.Edge 1494 vertex a b

/-- Each displayed edge is a real tick, tight for all four prices. -/
def Row (x y : Nat) (s t : Label) (m : Int) : Prop :=
  tick 1494 x = y ∧ vertex x = s ∧ vertex y = t ∧ gain 1494 x = m ∧ Tight s t m

instance (x y : Nat) (s t : Label) (m : Int) : Decidable (Row x y s t m) := by
  unfold Row
  infer_instance

theorem witnesses :
    Row 2 7   (2,2,2,2) (6,4,4,5) 1 ∧
    Row 7 14  (6,4,4,5) (1,1,1,7) 1 ∧
    Row 28 58 (1,1,1,7) (4,3,7,3) 1 ∧
    Row 12 2  (4,3,7,3) (2,2,2,2) (-2) := by decide +kernel

/-- The two changes of representative needed to close this abstract walk. -/
theorem collisions : vertex 14 = vertex 28 ∧ vertex 58 = vertex 12 := by
  obtain ⟨_, h, k, l⟩ := witnesses
  exact ⟨h.2.2.1.trans k.2.1.symm, k.2.2.1.trans l.2.1.symm⟩

/-- Every joint edge projects to the certified 14-state reader graph. -/
theorem upper : NoPositiveCycle (edges 1 4) :=
  (Joint.project (f := vertex) Prod.fst Reader14.tracks Reader14.feasible).noPositiveCycle

/-- A closed walk of length four gains one bit. No rational bound on
all joint cycles can be strictly less than 1/4. -/
theorem lower {a b : Int} (h : NoPositiveCycle (edges a b)) : b ≤ 4*a := by
  obtain ⟨r, s, t, u⟩ := witnesses
  apply Joint.quarter h 2 7 28 12
  · rw [r.1, s.1, t.1, u.1]
    exact ⟨rfl, collisions.1, collisions.2, rfl⟩
  · exact ⟨r.2.2.2.1, s.2.2.2.1, t.2.2.2.1, u.2.2.2.1⟩

theorem no_improvement {a b : Int} (faster : 4*a < b) (p : Label → Int) :
    ¬ Potential (edges a b) p := by
  intro h
  have := lower h.noPositiveCycle
  omega

#print axioms witnesses
#print axioms collisions
#print axioms upper
#print axioms lower
#print axioms no_improvement

end Joint1494
