import OELGroupingGuarded
import Record52
import RecordOne

/-!
# Applying the guarded composition theorem to the 1494 scanner

The first five recovered constraints are a test of composition at mixed
thresholds. The rate improves only in the second test, which uses GGGG
and the 40-move record 1. Both conclusions quantify over every starting
integer, including zero, and every time horizon.
-/

namespace Guarded1494
open SmallMachineRegular (width)
open SmallMachineSlow (tick run)
open OELGrouping OELGrouping.Exclusions

/-- Even below the threshold, the next width can exceed the old one
by at most one. Zero is fixed. -/
theorem crossing (W x : Nat) (hx : width x < W) : width (tick 1494 x) ≤ W := by
  by_cases z : x = 0
  · rw [z, SmallMachine1494Top.zero, digits, SmallMachine1494Top.width_zero]
    exact Nat.zero_le _
  rw [digits] at hx ⊢
  have := SmallMachine1494Top.dichotomy z
  omega

/-- The zero move is absent at positive widths. Using the full alphabet
here would admit the spurious high-width rhythm GGG0. -/
theorem alphabet (W : Nat) (pos : 0 < W) : AlphabetFrom 1494 W moves := by
  intro x hx
  have h : x ≠ 0 := by
    intro z
    rw [z, digits, SmallMachine1494Top.width_zero] at hx
    omega
  rw [signed]
  rcases SmallMachine1494Top.dichotomy h with e | e
  · exact List.mem_cons.mpr (.inl (by omega))
  · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (by omega)))

theorem fourGrowth : Avoids 1494 [fourG] := by
  intro w hw
  rw [List.mem_singleton.mp hw]
  exact noGGGG

theorem fiveStarts : AvoidsFrom 1494 5 [record52] := by
  intro w hw
  rw [List.mem_singleton.mp hw]
  exact exclude52

theorem wideStarts : AvoidsFrom 1494 49 [recordOne] := by
  intro w hw
  rw [List.mem_singleton.mp hw]
  exact excludeOne

/-- Base case with the only unconditional restriction needed for the rate. -/
theorem quarterBound (x t : Nat) :
    4 * ((width (run 1494 x t) : Int) - ↑(max (width x) 1)) ≤ t + (9 : Int) := by
  simpa using quarter.boundFrom (by decide) (crossing 1) (alphabet 1 (by decide))
    (fourGrowth.fromWidth 1) x t

def control := [fourG] ++ fourWords ++ [record52]

theorem controlAvoids : AvoidsFrom 1494 5 control :=
  ((fourGrowth.append excludesFour).fromWidth 0).append fiveStarts

def controlPrice (v : Vertex control) : Int :=
  3 * (v.val.takeWhile (· == 1)).length

theorem controlChecked : Checked moves control 1 4 9 controlPrice := by decide +kernel

/-- Exercise the five-bit threshold together with all four unconditional
recoveries from the audit and the known four-gain exclusion. -/
theorem controlBound (x t : Nat) :
    4 * ((width (run 1494 x t) : Int) - ↑(max (width x) 5)) ≤ t + (9 : Int) := by
  simpa using controlChecked.boundFrom (by decide) (crossing 5) (alphabet 5 (by decide))
    controlAvoids x t

/-- SGGG still closes a loop in the control graph. This establishes a
limitation of these five discoveries, even when used together. -/
theorem control_lower {a b d : Int} {p : Vertex control → Int}
    (h : Checked moves control a b d p) : b ≤ 4*a := by
  let c (w : Word) := context control (w ++ [-2,1,1,1])
  have step (i : Int) (w : Word) (hi : i ∈ moves)
      (ok : Allowed control i (w ++ [-2,1,1,1])) :
      b*i - a + p (c w) ≤ p (c (i::w)) := by
    have e := (h.2 (c w) (List.mem_attach ..)).2 i hi ((allowed_iff ..).mpr ok)
    unfold c at *
    rwa [context_step] at e
  have e1 := step 1 [] (by decide) (by decide +kernel)
  have e2 := step 1 [1] (by decide) (by decide +kernel)
  have e3 := step 1 [1,1] (by decide) (by decide +kernel)
  have e4 := step (-2) [1,1,1] (by decide) (by decide +kernel)
  rw [show c [-2,1,1,1] = c [] by decide +kernel] at e4
  omega

theorem improvedAvoids : AvoidsFrom 1494 49 [fourG, recordOne] :=
  (fourGrowth.fromWidth 0).append wideStarts

/-- The first strict drop in the ceiling in notes/1494-speed.md, section 6. -/
theorem improvedBound (x t : Nat) :
    13 * ((width (run 1494 x t) : Int) - ↑(max (width x) 49)) ≤ 3 * (t : Int) + 39 :=
  improved.boundFrom (by decide) (crossing 49) (alphabet 49 (by decide)) improvedAvoids x t

#print axioms OELGrouping.Exclusions.Checked.boundFrom
#print axioms quarterBound
#print axioms controlBound
#print axioms control_lower
#print axioms improvedBound
#print axioms improved_lower
end Guarded1494
