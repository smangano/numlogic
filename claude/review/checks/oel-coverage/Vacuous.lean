import OELCoverage1494
/-! Bad-cop check for PR 117: `Checked` and `Covers` say nothing until the reader's height and labels are tied to a fixed
measurement. A one-state reader with zero charges and one label is accepted for 1494 and for 11286 (which appears to escape),
with the guard true on every input.  Run from the repository root:  lake env lean claude/review/checks/oel-coverage/Vacuous.lean -/
namespace OELCoverage.Vacuous
open SmallMachineSlow

def reader : Reader 1 := ⟨0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0⟩
def guard : Fin 1 → Bool := fun _ => true
def edges : Graph := fun i j => if i = 0 ∧ j = 0 then some 0 else none
def rows : List (Row 1) :=
  [(⟨0,0,0,false⟩,0), (⟨0,0,0,true⟩,0), (⟨1,0,0,false⟩,0), (⟨1,0,0,true⟩,0), (⟨2,0,0,false⟩,0), (⟨2,0,0,true⟩,0)]

theorem ok1494 : Checked 1494 reader guard edges rows 0 := by decide +kernel
theorem ok11286 : Checked 11286 reader guard edges rows 0 := by decide +kernel
theorem covers1494 : Covers 1494 reader guard edges := ok1494.sound
theorem covers11286 : Covers 11286 reader guard edges := ok11286.sound
#print axioms covers11286
#print axioms OELCoverage.Checked.sound
#print axioms OELCoverage.Submission1494.top_drop
end OELCoverage.Vacuous
