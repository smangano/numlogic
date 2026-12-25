import SmallMachineExtension1494Endings
/-! Scratch check for the review of PR 83 (head 1864a6e): the hypotheses of `three_of_boundary`, `three_of_end` and
`three_of_spacing` are false.  At padded width 45 the inputs 11158733979778 and 13294567981384 tie through two extra
bits, and after their last disagreement the two columns share ten Bs, so both finish with B.  That is obstruction (1)
of `notes/1494-endings.md` on complete columns of real inputs.  Three bits still separate the pair (`claude_split45`),
so this refutes the sufficient conditions, not the three-bit question.  The general lemmas keep the width a variable,
for the reason given in `NoShape.lean`. -/
open SmallMachineSlow SmallMachineGrowth SmallMachine1494.Extensions

theorem claude_refute_end {n x z : Nat} {u v p q s : List State} (hx : x < 2^n) (hz : z < 2^n)
    (tie : Agree n x z 2) (cu : start 1494 x n = u) (cv : start 1494 z n = v)
    (eu : u = p ++ s) (ev : v = q ++ s) (ne : p ≠ q) (last : s.getLast? = some 1) :
    ¬ TwoBitBoundary n := by
  intro h
  have e := h x z hx hz tie
  rw [cu, cv] at e
  exact (e p q s eu ev ne).1 last

theorem claude_boundary_all {n : Nat} (bad : ¬ TwoBitBoundary n) : ¬ (∀ n, TwoBitBoundary n) :=
  fun h => bad (h n)

theorem claude_end_all {n : Nat} (bad : ¬ TwoBitBoundary n) : ¬ (∀ n, TwoBitEnd n) :=
  fun h => bad (fun x z hx hz t => (h n x z hx hz t).check)

theorem claude_spacing_all {n : Nat} (bad : ¬ TwoBitBoundary n) : ¬ (∀ m, 1 ≤ m → SpacingTest m) :=
  fun h => bad (fun x z hx hz t => (end_of_spacing n (fun m hm _ => h m hm) x z hx hz t).check)

theorem claude_tied45 : Agree 45 11158733979778 13294567981384 2 := by
  have answers : ∀ j : Fin 3, ∀ t : Fin (2^j.val),
      run 1494 (11158733979778 + 2^45*t.val) (45+j.val) =
      run 1494 (13294567981384 + 2^45*t.val) (45+j.val) := by decide +kernel
  exact fun j hj t ht => answers ⟨j, by omega⟩ ⟨t, ht⟩

/-- Three bits still separate this pair. -/
theorem claude_split45 :
    run 1494 (11158733979778 + 2^45*5) 48 = 1872766 ∧
    run 1494 (13294567981384 + 2^45*5) 48 = 12473155 := by decide +kernel

def claude_p45 : List State := [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,2,1,0,0,0,0,0,0,0,0,0]
def claude_q45 : List State := [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,2,1]
def claude_s45 : List State := [1,1,1,1,1,1,1,1,1,1]

theorem claude_columns45 :
    start 1494 11158733979778 45 = claude_p45 ++ claude_s45 ∧
    start 1494 13294567981384 45 = claude_q45 ++ claude_s45 := by decide +kernel

theorem claude_differ45 : claude_p45 ≠ claude_q45 := by decide
theorem claude_last45 : claude_s45.getLast? = some 1 := by decide
theorem claude_lt45a : 11158733979778 < 2^45 := by decide +kernel
theorem claude_lt45b : 13294567981384 < 2^45 := by decide +kernel

theorem claude_no_boundary45 : ¬ TwoBitBoundary 45 :=
  claude_refute_end claude_lt45a claude_lt45b claude_tied45 claude_columns45.1 claude_columns45.2 rfl rfl
    claude_differ45 claude_last45

theorem claude_boundary_false : ¬ (∀ n, TwoBitBoundary n) := claude_boundary_all claude_no_boundary45
theorem claude_end_false : ¬ (∀ n, TwoBitEnd n) := claude_end_all claude_no_boundary45
theorem claude_spacing_false : ¬ (∀ m, 1 ≤ m → SpacingTest m) := claude_spacing_all claude_no_boundary45

#print axioms claude_tied45
#print axioms claude_split45
#print axioms claude_columns45
#print axioms claude_no_boundary45
#print axioms claude_boundary_false
#print axioms claude_end_false
#print axioms claude_spacing_false
