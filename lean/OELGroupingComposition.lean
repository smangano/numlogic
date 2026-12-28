import OELGroupingExclusions

/-!
# Two independent exclusions can improve a growth bound

Synthetic controls. Graph one forbids two consecutive gains. Graph two
forbids gain, hold, gain. Their readers need not share any state.
The joint bound is sharp for the move language, with no claim that
the scanner realizes every word in that language.
-/

namespace OELGrouping.Exclusions.Example
open SmallMachineSlow (run)
open SmallMachineRegular (width)
open Cycles

def moves : Word := [1, 0, -1]
def first : List Word := [[1,1]]
def second : List Word := [[1,0,1]]
def both := first ++ second

def one : Graph 3 where
  move i := if i = 0 then 1 else if i = 1 then 0 else -1
  edge i j := decide (i ≠ 0 ∨ j ≠ 0)

/-- A transition into a hold goes to label 1 after a gain, to label 2 otherwise. -/
def two : Graph 4 where
  move i := if i = 0 then 1 else if i = 3 then -1 else 0
  edge i j := decide ((j = 1 → i = 0) ∧ (i = 0 → j ≠ 2) ∧ (i = 1 → j ≠ 0))

theorem shared : states both = [[], [1], [0,1]] := by decide +kernel

theorem individually :
    Checked moves first 1 2 1 (propose moves first 1 2) ∧
    Checked moves second 1 1 0 (propose moves second 1 1) := by decide +kernel

theorem joint : Checked moves both 1 3 2 (propose moves both 1 3) := by decide +kernel

/-- Apply two independent tracking proofs to the same machine. -/
theorem combined {c : Nat} {v : Nat → Fin 3} {u : Nat → Fin 4}
    (h : Tracks c one v) (k : Tracks c two u) (x t : Nat) :
    3 * ((width (run c x t) : Int) - width x) ≤ t + 2 := by
  have f : Avoids c first := by
    simpa [first, Avoids] using h.excludes (w := [1,1]) (by decide +kernel)
  have g : Avoids c second := by
    simpa [second, Avoids] using k.excludes (w := [1,0,1]) (by decide +kernel)
  simpa using joint.bound (alphabet_of_tracks h (by decide +kernel)) (f.append g) x t

/-- Nonvacuity control. Both abstract graphs cover the existing halving
scanner. Its sharper bound in Controls.bounded uses more information. -/
theorem halve (x t : Nat) :
    3 * ((width (run 7998 x t) : Int) - width x) ≤ t + 2 := by
  have lift {n : Nat} (g : Graph n) (f : Fin 2 → Fin n)
      (mv : ∀ i, g.move (f i) = Controls.halve.move i)
      (ed : ∀ i j, Controls.halve.edge i j = true → g.edge (f i) (f j) = true) :
      Tracks 7998 g (fun y => f (OELCoverage.last Controls.reader Controls.reader.root y)) := by
    intro y
    obtain ⟨he, hm⟩ := Controls.tracks y
    exact ⟨ed _ _ he, (mv _).trans hm⟩
  exact combined
    (lift one (fun i => if i = 0 then 1 else 2) (by decide +kernel) (by decide +kernel))
    (lift two (fun i => if i = 0 then 2 else 3) (by decide +kernel) (by decide +kernel)) x t

/-- Dropping the second restriction permits the cycle (1,0). -/
theorem first_lower {a b : Int} (h : NoPositiveCycle (Edge moves first a b)) : b ≤ 2*a := by
  let e := context first []
  let g := context first [1]
  have step : Edge moves first a b g (b*1-a) e :=
    ⟨1, by decide, by decide +kernel, by decide +kernel, rfl⟩
  have back : Edge moves first a b e (b*0-a) g :=
    ⟨0, by decide, by decide +kernel, by decide +kernel, rfl⟩
  have := h (.cons step (.cons back (.nil _)))
  omega

/-- Dropping the first restriction permits the all-gain loop. -/
theorem second_lower {a b : Int} (h : NoPositiveCycle (Edge moves second a b)) : b ≤ a := by
  let g := context second [1]
  have step : Edge moves second a b g (b*1-a) g :=
    ⟨1, by decide, by decide +kernel, by decide +kernel, rfl⟩
  have := h (.cons step (.nil _))
  omega

/-- Even together the two restrictions permit the cycle (1,0,0). -/
theorem joint_lower {a b : Int} (h : NoPositiveCycle (Edge moves both a b)) : b ≤ 3*a := by
  let e := context both []
  let g := context both [1]
  let z := context both [0,1]
  have gain : Edge moves both a b g (b*1-a) e :=
    ⟨1, by decide, by decide +kernel, by decide +kernel, rfl⟩
  have hold : Edge moves both a b z (b*0-a) g :=
    ⟨0, by decide, by decide +kernel, by decide +kernel, rfl⟩
  have back : Edge moves both a b e (b*0-a) z :=
    ⟨0, by decide, by decide +kernel, by decide +kernel, rfl⟩
  have := h (.cons gain (.cons back (.cons hold (.nil _))))
  omega

theorem no_faster (p : Vertex both → Int) (d : Int) : ¬ Checked moves both 1 4 d p :=
  fun h => by have := joint_lower h.potential.noPositiveCycle; omega

/-- Reject a missing start-up allowance, corrupt prices, and a zero denominator. -/
theorem rejected :
    ¬ Checked moves both 1 3 1 (propose moves both 1 3) ∧
    ¬ Checked moves both 1 3 2 (fun _ => 0) ∧
    ¬ Checked moves both 1 0 0 (fun _ => 0) := by decide +kernel

end OELGrouping.Exclusions.Example
