import SmallMachine1494SymbolicRecordTree
import SmallMachine1494SymbolicFilter16Table

/-! # Parameters for the sixteen-state record tree -/

namespace SmallMachine1494Symbolic.Sixteen

def cfg : Blind.Config := ⟨16, 20, 14, step16, 18, by decide +kernel⟩

abbrev criterion (w : List SmallMachine1494Lift.Tag) := DeterministicColors w cfg.depth cfg.colors

abbrev Safe := RecordTree.Safe cfg criterion
abbrev FilterOK := RecordTree.FilterOK cfg
abbrev Excluded := RecordTree.Excluded criterion
abbrev Checks := @RecordTree.Checks cfg criterion
export RecordTree (Tree sound join_safe)

namespace Excluded
export RecordTree.Excluded (cons nil)
end Excluded

end SmallMachine1494Symbolic.Sixteen
