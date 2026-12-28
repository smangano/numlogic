import SmallMachine1494SymbolicTwoLoops
import SmallMachine1494SymbolicDepth

/-!
# The shortest branching test

When both returns consist of one label, six unordered pairs remain.
For each pair a word of at most three blocks already fails the four-step
lift filter. These negative controls allow arbitrary initial and terminal
bits. Any prefix and any right context can only restrict them further.
-/

namespace SmallMachine1494Symbolic.TwoLoops
open SmallMachine1494Lift

/-- False means ab and true means ba. Sort the two letters first. -/
def obstruction (a b : Tag) : List Bool :=
  if a = 0 then
    if b = 1 then [false,false]
    else if b = 2 then [true,false,false]
    else [true,false]
  else if a = 1 then
    if b = 2 then [false,true,false] else [true]
  else [true,false]

private theorem bad : ∀ a b : Tag, a < b →
    run4 0 (encode [a,b] [b,a] (obstruction a b)) = 6 := by
  decide +kernel

theorem encode_flip (a b : List Tag) (bits : List Bool) :
    encode b a (bits.map Bool.not) = encode a b bits := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => cases bit <;> simp [encode,ih]

theorem Tree.swap {x a b : List Tag} (h : Tree x a b) : Tree x b a := by
  intro bits d
  rw [← encode_flip b a bits]
  exact h _ _

/-- No two distinct single-label returns work, even for the weaker
test that requires only paired choices ab and ba. -/
theorem no_single_returns (x : List Tag) (a b : Tag) (diff : a ≠ b) :
    ¬ Tree x [a,b] [b,a] := by
  intro tree
  rcases Nat.lt_or_gt_of_ne (show a.val ≠ b.val from fun eq => diff (Fin.ext eq)) with lt | gt
  · exact depth4_accepted (tree.free (obstruction a b) 4) (bad a b lt)
  · exact depth4_accepted (tree.swap.free (obstruction b a) 4) (bad b a gt)

/-- A genuine example. There are two successive width records after the
departure, but exchanging the two labels and then keeping them fails. -/
theorem first_records :
    Path 0 [1,2,3] 7 ∧ Path 1 [2] 3 ∧ Path 3 [3] 7 ∧
      ¬ LiftDepth 4 [3,2,2,3] := by
  refine ⟨?_,?_,?_,fun lift => depth4_accepted lift (by decide +kernel)⟩
  all_goals simp only [Path]; decide +kernel

end SmallMachine1494Symbolic.TwoLoops
