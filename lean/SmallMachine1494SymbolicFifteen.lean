import SmallMachine1494SymbolicSeparation
import SmallMachine1494SymbolicThirteen
import SmallMachine1494SymbolicBlindRows
import SmallMachine1494SymbolicFifteenCover
import SmallMachine1494SymbolicFifteenColors

/-!
# At least fifteen states for a full symbolic certificate on 1494

Claude's two depth-15 computations test gaps 17 and 19. One kernel
replay suffices. Shorten at the last return to zero, then cover the
positive walks with the 19-tick deadline. The smaller palette and
stricter deadline follow by monotonicity. Both transfer to full readers.

The filter and search proofs use no solver verdict or list-completeness
assumption. In particular the 22 forbidden factors are checked exactly
where they are used, independently of how they were selected.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

theorem record_not_thirteen : Separated 19 15 13 := by
  apply Separated.of_positive
  intro v walk pos det
  have live := depth15_accepted det.live
  have step : step15 0 1 = 2 := by decide +kernel
  rw [List.foldl_cons,step] at live
  exact Fifteen.covered
    ⟨depth15_accepted, Blind.all_checked, Fifteen.exclude_blocks depth15_accepted⟩
    v walk pos live det.live det.word_colorable (fun _ sub => det.segment sub (Nat.le_refl _))

theorem record_not_twelve : Separated 17 15 12 :=
  record_not_thirteen.mono (by decide) (by decide) (by decide)

/-- The gap-19 exclusion applies to all deeper first arrivals too,
with the coloring tested at their own depth. -/
theorem record_not_thirteen_later {k : Nat} (deep : 15 ≤ k) : Separated 19 k 13 :=
  record_not_thirteen.mono (by decide) deep (by decide)

theorem Recognizer.at_least_fourteen {m : Nat} (A : Recognizer m) (c : Certificate A.accepts) :
    14 ≤ m :=
  Separated.lower (M := 13) (k := 15) record_not_twelve (by decide) A c

theorem Recognizer.at_least_fifteen {m : Nat} (A : Recognizer m) (c : Certificate A.accepts) :
    15 ≤ m :=
  Separated.lower (M := 14) (k := 15) record_not_thirteen (by decide) A c

end SmallMachine1494Symbolic
