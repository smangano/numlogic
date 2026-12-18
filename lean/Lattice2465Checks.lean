import Lattice2465

/-! Small kernel evaluations and the trust audit for the full computation. -/
namespace Lattice2465.Tests

private def signed : Fin 2 → Int := fun i => if i.val = 0 then -3 else 4
private def triple : Fin 3 → Int := fun i =>
  if i.val = 0 then 8 else if i.val = 1 then 12 else 18

example : C signed 0 = -4 ∧ C signed 1 = 6 := by decide +kernel
example : orbit triple 8 = triple := by
  funext i
  exact (by decide +kernel : ∀ j, orbit triple 8 j = triple j) i
example : evenCount triple 8 = 3 := by decide +kernel

-- An E tick would remove the sole witness for the preceding A.
example : covered 1 (halves 1 [⟨3,1,0⟩, ⟨4,0,0⟩]) = false := by decide +kernel

-- This branch closes at tick 102. Running out of fuel there is a failure.
example : check 1 102 0 0 1 [⟨0,0,0⟩, ⟨1,0,0⟩] = false := by decide +kernel
example : check 1 103 0 0 1 [⟨0,0,0⟩, ⟨1,0,0⟩] = true := by decide +kernel

-- A complete nontrivial tree, including both kinds of branch.
set_option maxRecDepth 50000 in
set_option maxHeartbeats 3000000 in
example : root 3 = true := by decide +kernel

#check @no_24_65
#print axioms exclusion_of_sweep
#print axioms exhaustive
#print axioms no_24_65

end Lattice2465.Tests
