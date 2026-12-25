import SmallMachineExtension1494
/-! Scratch check for the review of PR 83 (head cb1305f): the hypothesis of `three_sufficient`, the two-bit shape
at every width, is false at width 36.  The general lemmas keep the width a variable: with the literal 36 the
elaborator tries to evaluate `start 1494 x 36` while looking for further arguments, and times out. -/
open SmallMachineSlow SmallMachineGrowth SmallMachine1494.Extensions

theorem claude_refute {n x z : Nat} {u v : List State} (hx : x < 2^n) (hz : z < 2^n)
    (tie : Agree n x z 2) (cu : start 1494 x n = u) (cv : start 1494 z n = v)
    (ns : ¬ Shape u v) : ¬ TwoBitShape n := by
  intro h
  have s := h x z hx hz tie
  rw [cu, cv] at s
  exact ns s

theorem claude_refute_all {n : Nat} (bad : ¬ TwoBitShape n) : ¬ (∀ n, TwoBitShape n) :=
  fun h => bad (h n)

theorem claude_tied36 : Agree 36 58654196736 4556333128 2 := by
  have answers : ∀ j : Fin 3, ∀ t : Fin (2^j.val),
      run 1494 (58654196736 + 2^36*t.val) (36+j.val) =
      run 1494 (4556333128 + 2^36*t.val) (36+j.val) := by decide +kernel
  exact fun j hj t ht => answers ⟨j, by omega⟩ ⟨t, ht⟩

/-- Three bits still separate this pair, so it is no counterexample to the three-bit question. -/
theorem claude_split36 :
    run 1494 (58654196736 + 2^36*4) 39 = 62492896359 ∧
    run 1494 (4556333128 + 2^36*4) 39 = 57012971136 := by decide +kernel

def claude_u36 : List State := [0,2,1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,1,0,2,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def claude_v36 : List State := [0,2,1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

theorem claude_columns36 :
    start 1494 58654196736 36 = claude_u36 ∧ start 1494 4556333128 36 = claude_v36 := by
  decide +kernel

/-- The columns first differ at position 18 as B against A. -/
theorem claude_not_shape : ¬ Shape claude_u36 claude_v36 := by
  simp [Shape, claude_u36, claude_v36]

theorem claude_lt1 : 58654196736 < 2^36 := by decide +kernel
theorem claude_lt2 : 4556333128 < 2^36 := by decide +kernel

theorem claude_no_shape36 : ¬ TwoBitShape 36 :=
  claude_refute claude_lt1 claude_lt2 claude_tied36 claude_columns36.1 claude_columns36.2 claude_not_shape

theorem claude_hypothesis_false : ¬ (∀ n, TwoBitShape n) := claude_refute_all claude_no_shape36

#print axioms claude_tied36
#print axioms claude_split36
#print axioms claude_columns36
#print axioms claude_not_shape
#print axioms claude_no_shape36
#print axioms claude_hypothesis_false
