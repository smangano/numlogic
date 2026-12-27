import SmallMachine1494SymbolicBlindD16Data
import SmallMachine1494SymbolicDerivation
import SmallMachine1494SymbolicTree

/-!
# Controls for the depth-16 checkers

Import both tree checkers together. A deadline is inclusive, and an
unfinished branch cannot use a table index or a cut certificate unchecked.
-/

namespace SmallMachine1494Symbolic.Sixteen

private def root : RecordTree.Node := ⟨[1], ⟨1, 2, 20, 2⟩⟩

-- A final crossing on the deadline succeeds. Expiry only rules out an
-- unfinished walk. The lookup index is deliberately out of range.
example : Blind.stops Blind.D16.table ⟨1,65536,0,2⟩ Blind.D16.table.size = true :=
  by decide +kernel
example : Blind.stops Blind.D16.table ⟨65536,131072,0,2⟩ Blind.D16.table.size = false :=
  by decide +kernel

-- A mismatched table entry, an empty block family and repeated cuts
-- cannot close the root. An empty cut list tests the prefix itself.
example : RecordTree.verify Blind.D16.table [] root (.stop 0) = false := by decide +kernel
example : RecordTree.verify Blind.D16.table [] root .factor = false := by decide +kernel
example : RecordTree.verify Blind.D16.table [] root (.clique []) = false := by decide +kernel
example : RecordTree.verify Blind.D16.table [] root (.clique (List.replicate 15 0)) = false :=
  by decide +kernel

-- Unjustified equality and an invented cache edge cannot force rejection.
example : Merge.check step16 18 [1] 14 (.finish [[0,1]]) = false := by decide +kernel
example : Merge.cachedCheck step16 18 [1] 1 (.finish [[0],[1]]) [2] = false := by decide +kernel

end SmallMachine1494Symbolic.Sixteen
