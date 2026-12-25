import SmallMachine20358Sibling
/-! Scratch check for the review of PR 84 (head 36269a9): on 20358 two extra bits do not suffice.  At padded
width 31 the inputs 892699114 and 883895563 give the same seven answers through two extra bits and different
answers on the high input 5 after 34 ticks.  So `Sufficient 2` is false, the hypothesis of
`sufficient_of_exclusion` is false, and by `necessary` the obstruction exists at child width 32 for every
precision m.  Three bits separate this pair; whether three bits suffice at every width is not decided here. -/
open SmallMachineSlow SmallMachineGrowth SmallMachine20358

theorem claude_tied31 : Agree 31 892699114 883895563 2 := by
  have answers : ∀ j : Fin 3, ∀ t : Fin (2^j.val),
      run 20358 (892699114 + 2^31*t.val) (31+j.val) =
      run 20358 (883895563 + 2^31*t.val) (31+j.val) := by decide +kernel
  exact fun j hj t ht => answers ⟨j, by omega⟩ ⟨t, ht⟩

theorem claude_split31 :
    run 20358 (892699114 + 2^31*5) 34 = 3677043936995 ∧
    run 20358 (883895563 + 2^31*5) 34 = 1275460566637 := by decide +kernel

theorem claude_lt31a : 892699114 < 2^31 := by decide
theorem claude_lt31b : 883895563 < 2^31 := by decide

/-- Two extra bits do not determine every higher-input response on 20358. -/
theorem claude_two_insufficient : ¬ Sufficient 2 := by
  intro h
  have e := h 31 892699114 883895563 claude_lt31a claude_lt31b claude_tied31 3 3 (Nat.le_refl 3) 5 (by decide)
  have s := claude_split31
  have e' : run 20358 (892699114 + 2^31*5) 34 = run 20358 (883895563 + 2^31*5) 34 := e
  rw [s.1, s.2] at e'
  exact absurd e' (by decide)

/-- The hypothesis of `sufficient_of_exclusion` is false. -/
theorem claude_exclusion_false : ¬ (∀ n, ∃ m, ¬ Obstruction (n+1) m) :=
  fun h => claude_two_insufficient (sufficient_of_exclusion h)

theorem claude_columns31 :
    start 20358 892699114 31 = [1,1,2,0,2,0,1,1,1,0,0,1,1,1,0,2,0,1,1,2,0,2,1,2,0,2,0,0,0,0,0] ∧
    start 20358 883895563 31 = [1,1,2,0,2,0,1,1,0,2,0,1,1,1,1,0,0,1,1,2,0,2,1,2,0,2,0,0,0,0,0] := by decide +kernel

/-- The obstruction of PR 84 occurs at child width 32, at every precision. -/
theorem claude_obstruction32 (m : Nat) : Obstruction 32 m :=
  necessary claude_lt31a claude_lt31b claude_tied31
    (by rw [claude_columns31.1, claude_columns31.2]; decide) m

#print axioms claude_tied31
#print axioms claude_split31
#print axioms claude_two_insufficient
#print axioms claude_exclusion_false
#print axioms claude_columns31
#print axioms claude_obstruction32
