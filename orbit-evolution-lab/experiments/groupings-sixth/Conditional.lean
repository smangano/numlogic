import Bounds
import GraphUpper
import Long65
import Long80
import Long88

/-!
# The exact premise still needed to apply the graph theorem to 1494

Six words were checked in the guarded composition experiment. The three
longest cases are checked in this pilot. The remaining exclusions are
explicit hypotheses. No external SAT result is used here.
-/

namespace Sixth1494
open OELGrouping OELGrouping.Exclusions
open SmallMachineRegular (width)
open SmallMachineSlow (run)

/-- All indices refer to the original 91-record list, in its original order. -/
def established : List Word :=
  [record1, record7, record21, record22, record24, record52, record65, record80, record88]

def remaining := records.filter (fun w => !established.contains w)

theorem size : records.length = 91 ∧ remaining.length = 82 := by decide +kernel

theorem verified : AvoidsFrom 1494 143 established := by
  have one : record1 = Guarded1494.recordOne := by decide +kernel
  have four : [record7,record21,record22,record24] = Guarded1494.fourWords := by decide +kernel
  have small : record52 = Guarded1494.record52 := by decide +kernel
  have a : record65 = Covers.word65 := by decide +kernel
  have b : record80 = Covers.word80 := by decide +kernel
  have c : record88 = Covers.word88 := by decide +kernel
  intro w hw x t hx
  have part : established =
      [Guarded1494.recordOne] ++ Guarded1494.fourWords ++
      [Guarded1494.record52, Covers.word65, Covers.word80, Covers.word88] := by
    rw [established, one, ← four, small, a, b, c]
    rfl
  rw [part, List.mem_append, List.mem_append] at hw
  rcases hw with (hw | hw) | hw
  · exact Guarded1494.wideStarts w hw x t (by omega)
  · exact Guarded1494.excludesFour w hw x t
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact Guarded1494.exclude52 x t (by omega)
    · exact Covers.exclude65 x t (by omega)
    · exact Covers.exclude80 x t hx
    · exact Covers.exclude88 x t (by omega)

theorem allFrom (pending : AvoidsFrom 1494 143 remaining) :
    AvoidsFrom 1494 143 forbidden := by
  intro w hw x t hx
  rcases List.mem_append.mp hw with g | record
  · exact Guarded1494.fourGrowth w g x t
  by_cases known : w ∈ established
  · exact verified w known x t hx
  · exact pending w (List.mem_filter.mpr ⟨record,by simp [known]⟩) x t hx

/-- Conditional on the remaining 82 exclusions, for all widths and times. -/
theorem bound_if (pending : AvoidsFrom 1494 143 remaining) (x t : Nat) :
    6 * ((width (run 1494 x t) : Int) - ↑(max (width x) 143)) ≤ (t : Int) + 41 := by
  simpa using upper.boundFrom (by decide) (Guarded1494.crossing 143)
    (Guarded1494.alphabet 143 (by decide)) (allFrom pending) x t

#print axioms size
#print axioms verified
#print axioms bound_if
end Sixth1494
