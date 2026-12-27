import SmallMachine1494SymbolicRecordTree
import SmallMachine1494SymbolicFilter16Table

/-! # Parameters for the sixteen-state record tree -/

namespace SmallMachine1494Symbolic.Sixteen

def cfg : Blind.Config := ⟨16, 20, 14, step16, 18, by decide +kernel⟩

abbrev Safe := RecordTree.Safe cfg
abbrev FilterOK := RecordTree.FilterOK cfg
abbrev Excluded := RecordTree.Excluded cfg
abbrev Checks := @RecordTree.Checks cfg
export RecordTree (Tree sound join_safe)

namespace Excluded
export RecordTree.Excluded (cons nil)
end Excluded

end SmallMachine1494Symbolic.Sixteen
