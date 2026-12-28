import SmallMachine1494SymbolicRecordTree
import SmallMachine1494SymbolicFilter15Table

/-! # Parameters for the fifteen-state record tree -/

namespace SmallMachine1494Symbolic.Fifteen

def cfg : Blind.Config := ⟨15, 19, 13, step15, 18, by decide +kernel⟩

abbrev criterion (w : List SmallMachine1494Lift.Tag) := DeterministicColors w cfg.depth cfg.colors

abbrev Safe := RecordTree.Safe cfg criterion
abbrev FilterOK := RecordTree.FilterOK cfg
abbrev Excluded := RecordTree.Excluded criterion
abbrev Checks := @RecordTree.Checks cfg criterion
export RecordTree (Tree sound join_safe)

namespace Excluded
export RecordTree.Excluded (cons nil)
end Excluded

end SmallMachine1494Symbolic.Fifteen
