import Lattice2465Search

/-! The only compiler-trusted step. This evaluates the search from its
Lean definition. No external data or cached search outcomes are imported. -/
namespace Lattice2465

theorem exhaustive : sweep = true := by native_decide

end Lattice2465
