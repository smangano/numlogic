import SmallMachine17169Chain

/-! Isolate the one use of Lean's compiler for the large finite calculation. -/
namespace SmallMachine17169

theorem layers_checked : allLayers := by native_decide

end SmallMachine17169
