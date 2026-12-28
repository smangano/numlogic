import SmallMachine1494SymbolicDeterminism

/-!
# A false loop that survives every lift depth

At the two cuts of the genuine departure [1], one color permits every
power of that edge. Each power lifts indefinitely with free boundaries.
The second copy already has the wrong source parity for a path from zero.
This example addresses the splice test only. It supplies no record ray.
-/

namespace SmallMachine1494Symbolic.FalseLoop
open SmallMachine1494Lift

private theorem constant_projection (a : Tag) (n : Nat) :
    project (List.replicate n a) (parity a) =
      List.replicate n (projectTag a (parity a)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : initial (List.replicate n a) (parity a) = parity a := by
      cases n <;> rfl
    rw [List.replicate_succ, project, h, ih, List.replicate_succ]

/-- With the terminal bit equal to the repeated tag's parity,
the preimages cycle from 1 to 2 to 3 and back to 1. -/
theorem cycle (n d : Nat) :
    LiftDepth d (List.replicate n 1) ∧
    LiftDepth d (List.replicate n 2) ∧
    LiftDepth d (List.replicate n 3) := by
  induction d with
  | zero => exact ⟨trivial, trivial, trivial⟩
  | succ d ih =>
    exact ⟨⟨_, _, constant_projection 2 n, ih.2.1⟩,
           ⟨_, _, constant_projection 3 n, ih.2.2⟩,
           ⟨_, _, constant_projection 1 n, ih.1⟩⟩

/-- Every directed splice of a power is another power. -/
theorem one_color (n d : Nat) :
    DeterministicColors (List.replicate n 1) d 1 := by
  refine ⟨fun _ => 0, fun _ _ _ _ _ _ => rfl, ?_⟩
  intro i j _ _ _
  rw [List.take_replicate, List.drop_replicate, List.replicate_append_replicate]
  exact (cycle _ d).1

theorem departure : Path 0 [1] 1 := by
  rw [Path, Path]
  decide +kernel

theorem no_second_copy (w : List Tag) (z : Nat) : ¬ Path 0 (1 :: 1 :: w) z := by
  intro h
  rw [Path, Path] at h
  exact (by decide +kernel : SmallMachineSlow.low
    (SmallMachine1494Free.g (state (choice 1)) 0) ≠ parity 1) h.2.1

end SmallMachine1494Symbolic.FalseLoop
