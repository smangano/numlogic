import SmallMachine1494SymbolicSeparation
import SmallMachine1494SymbolicThirteen
import SmallMachine1494SymbolicFilter16
import SmallMachine1494SymbolicBlindD16Rows
import SmallMachine1494SymbolicSixteenCover
import SmallMachine1494SymbolicSixteenColors

/-!
# At least sixteen states for a full symbolic certificate on 1494

Claude's depth-16 search tests the spacing bound for a fifteen-state
reader. A record path meeting this deadline must use more than fourteen
live states. The remaining state is required for rejection.

After restarting at the last return to zero, the proof checks both
choices at every fork. It verifies rejected lift continuations, sets of
fifteen incompatible cuts and local deterministic coloring contradictions.
The solver and the external list of candidate words are not premises.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

theorem record_not_fourteen : Separated 20 16 14 := by
  apply Separated.of_positive
  intro v walk pos det
  have live := depth16_accepted det.live
  have step : step16 0 1 = 2 := by decide +kernel
  rw [List.foldl_cons, step] at live
  exact Sixteen.covered
    ⟨depth16_accepted, Blind.D16.all_checked, Sixteen.exclude_blocks depth16_accepted⟩
    v walk pos live det.live det.word_colorable (fun _ sub => det.segment sub (Nat.le_refl _))

/-- The same deadline and palette fail at every greater depth. -/
theorem record_not_fourteen_later {k : Nat} (deep : 16 ≤ k) : Separated 20 k 14 :=
  record_not_fourteen.mono (by decide) deep (by decide)

theorem Recognizer.at_least_sixteen {m : Nat} (A : Recognizer m) (c : Certificate A.accepts) :
    16 ≤ m :=
  Separated.lower (M := 15) (k := 16) record_not_fourteen (by decide) A c

end SmallMachine1494Symbolic
