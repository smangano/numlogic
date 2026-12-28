import SmallMachine1494SymbolicThirteen
import SmallMachine1494SymbolicPowerTransfer
import SmallMachine1494SymbolicFilter16
import SmallMachine1494SymbolicBlindD16M16Rows
import SmallMachine1494SymbolicSeventeenCover
import SmallMachine1494SymbolicSeventeenColors

/-!
# At least seventeen states for a full symbolic certificate on 1494

Claude's depth-16 power-conflict test uses the same reader at both
ends of a loop. Its repeated traversals need only be routes, even when
the resulting word would violate the record deadline. The stronger
condition follows from closure. Plain pairwise splicing does not give it.

The finite check keeps only positive record paths. It verifies every
branch, each lookup in the continuation table, and each forbidden block.
No solver output or externally supplied list of arrivals is assumed.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

/-- The first arrival at 65536 already contradicts closure at this budget. -/
theorem RecordRay.not_closed_22_15 (p : RecordRay 22 15) : ¬ p.Closed := by
  intro closed
  obtain ⟨v,walk,pos,read⟩ := p.records 16
  have det := p.colors read 16
  have live := depth16_accepted det.live
  have step : step16 0 1 = 2 := by decide +kernel
  rw [List.foldl_cons, step] at live
  apply Seventeen.covered
    ⟨depth16_accepted, Blind.D16M16.all_checked, Seventeen.exclude_blocks depth16_accepted⟩
    v walk pos live det.live det.word_colorable
  rintro w ⟨left,right,eq⟩
  change left ++ w ++ right = 1 :: v at eq
  rw [← eq] at read
  exact closed.power_colors read 16

/-- Count all states of the complete deterministic reader, including rejection. -/
theorem Recognizer.at_least_seventeen {m : Nat} (A : Recognizer m) (c : Certificate A.accepts) :
    17 ≤ m := by
  apply Classical.byContradiction
  intro small
  obtain ⟨p,closed⟩ := A.closedRay c (M := 16) (by omega) (by decide)
  exact RecordRay.not_closed_22_15 p closed

end SmallMachine1494Symbolic
